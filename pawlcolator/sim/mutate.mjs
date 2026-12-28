/** Removes each check of the pool program in turn. A test must fail every time, or that check is untested. `npm run mutate` */
import { execFile } from "node:child_process";
import { cpSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
const here = new URL(".", import.meta.url).pathname, program = join(here, "../program"), JOBS = 5;
const run = (cmd, args, cwd, env = {}) => new Promise((done) => execFile(cmd, args, { cwd, env: { ...process.env, ...env }, timeout: 120_000 }, (e, out, err) => done({ ok: !e, out: out + err })));
const jobs = [];
for (const f of ["Price.lean", ...readdirSync(join(program, "Pool/Actions")).map((f) => `Actions/${f}`)]) {
  const lines = readFileSync(join(program, "Pool", f), "utf8").split("\n");
  lines.forEach((l, i) => {
    const what = `${f.replace("Actions/", "")}:${i + 1} ${l.trim()}`;
    if (/^\s+(check \(|Scalar\.(require|when) |priceOk |emptyPlace portfolio )/.test(l)) jobs.push({ f, i, lines, what });
    // each part of an `a && b`, on its own
    const m = /^(\s+(?:check|Scalar\.require) \(|\s{4}(?=p\.))(.* && .*?)(&&|\) E\.\w+)$/.exec(l), parts = m?.[2].trim().split(" && ") ?? [];
    parts.forEach((part, k) => jobs.push({ f, i, lines, what: `${what}  WITHOUT  ${part}`, line: `${m[1]}${parts.map((x, n) => n === k ? "true" : x).join(" && ")}${m[3] === "&&" ? " &&" : m[3]}` }));
  });
}
// a check that closes a bracket is replaced, not removed
const without = (j) => j.line ? j.lines.map((l, k) => k === j.i ? j.line : l) : j.lines.map((l, k) => k !== j.i ? l : l.split("(").length < l.split(")").length ? `${/^\s+/.exec(l)[0]}Pure.pure ())` : "").filter((l, k) => k !== j.i || l);
const root = mkdtempSync(join(tmpdir(), "mutate-")), only = process.argv[2];
if (process.env.LIST) { console.log(jobs.map((j) => j.what).join("\n")); process.exit(0); }
const todo = only ? jobs.filter((j) => new RegExp(only).test(j.what)) : jobs, survived = [], total = todo.length;
await Promise.all(Array.from({ length: JOBS }, async (_, n) => {
  const dir = join(root, String(n)), P = ".lake/packages";
  if (!(await run("cp", ["-Rc", program, dir], here)).ok) cpSync(program, dir, { recursive: true });
  for (let j; (j = todo.shift());) {
    const at = join(dir, "Pool", j.f), so = join(dir, "build/pool.so");
    writeFileSync(at, without(j).join("\n")); rmSync(so, { force: true });
    let r = await run("lake", ["build", "Pool"], dir);
    if (r.ok) r = await run(`${P}/lean-svm/.lake/build/bin/lean-svm`, ["build", "Pool", "Pawlcolator.entrypoint", "-o", "build/pool.so"], dir,
      { LEAN_PATH: `${P}/lean-svm/.lake/build/lib/lean:${P}/percolator-lean/.lake/build/lib/lean:.lake/build/lib/lean` });
    if (!r.ok) console.log(`?    does not build   ${j.what}`);
    else {
      let t = await run("npx", ["tsx", "program.ts"], here, { POOL_SO: so });
      if (t.ok) t = await run("npx", ["tsx", "later.ts"], here, { POOL_SO: so });
      const hit = /^FAIL (.*?)  /m.exec(t.out);
      if (t.ok) survived.push(j.what);
      console.log(t.ok ? `MISS nobody noticed   ${j.what}` : `ok   ${j.what}   <- ${hit ? hit[1] : "crash"}`);
    }
    writeFileSync(at, j.lines.join("\n"));
  }
}));
rmSync(root, { recursive: true });
console.log(`\n${total} checks removed in turn, ${survived.length} not noticed`);
process.exit(survived.length ? 1 : 0);
