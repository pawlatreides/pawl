/** Downloads the six frozen programs from mainnet into programs/ and stops if a hash is not the one we tested. */
import { createHash } from "node:crypto";
import { mkdirSync, writeFileSync } from "node:fs";

const RPC = process.env.RPC_URL ?? "https://solana-rpc.publicnode.com";
const PROGRAMS = {
  core: ["5wKJyhyfQg7gWXkk6s8pMCCLBAFwzXJgsDNozaDDsGcp", 265912, "02ac408ab31285572d2da7a64c628ac7b5432a99470f1c15376c1e3853fc26bf"],
  insurance: ["Gd4tR9tp52ytHpZBmFUWQtKpRmBeNvzs6hj1tJfAWEMd", 47160, "c6ecb9d0f9c31bd3c69146a7e0e39c1c6e47f2a044c013ca5901531385fe18ec"],
  oracle: ["9Lcm7g1dEnyxr1d2LMoaKiU98tMZfBLhHwAiYfTERn1D", 67784, "99bd4b17936941b51f25f30bbf4420c2120f8bb5f1cf3ce20e9fded940f1ff64"],
  pawl: ["PAWL8V5e4PJCVpkpHrYaymhv7jEN6aqAUJGve1HZZn8", 15320, "e3ced5052621cf8cb9cd12e3d781b9ea855f8c47e5ada57074d0684fb2acaebd"],
  propamm: ["4WTUSzX5NFGt2v7vwQhrhBCjHSN8C9vWdXFrNQR5NFmR", 20504, "18e67cde02b55ef02ceba9f6ab7dbaf67dcd6f055a2bb4af208f08885d1227bd"],
  reward: ["9rTjz8B1BMDeppTZprA8NPGUEL5oNWex7D7drwd4XZez", 37864, "231e8039199b84627341254749da1030d07b1456c539266606598c5321f47b5a"],
};
const read = async (key, encoding) => {
  const r = await fetch(RPC, { method: "POST", headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "getAccountInfo", params: [key, { encoding }] }) });
  const v = (await r.json()).result?.value;
  if (!v) throw new Error(`no account ${key}`);
  return v.data;
};
const dir = new URL("./programs/", import.meta.url);
mkdirSync(dir, { recursive: true });
for (const [name, [id, size, sha]] of Object.entries(PROGRAMS)) {
  const { info } = (await read(id, "jsonParsed")).parsed;
  const code = Buffer.from((await read(info.programData, "base64"))[0], "base64").subarray(45, 45 + size); // 45 bytes of loader header
  const got = createHash("sha256").update(code).digest("hex");
  if (got !== sha) throw new Error(`${name}: hash is ${got}, expected ${sha}`);
  writeFileSync(new URL(`${name}.so`, dir), code);
  console.log(`ok   ${name}  ${sha}`);
}
