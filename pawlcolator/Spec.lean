/-!
# Pawlcolator: the one new program, as a checkable model

This is the SPEC, not the on-chain program. It says what the six actions do to the numbers and proves what that
gives depositors. It does not cover accounts, signatures, token calls, compute or compiled bytes.
Everything the trading engine does is `Step.engine`: it may change the pool's money in ANY way.
No imports. Check with: `lean pawlcolator/Spec.lean`
-/
set_option autoImplicit false

namespace Pawlcolator

/-- Fixed at set-up, for good. No action below can change them. Values are NOT decided yet. -/
structure Settings where
  /-- Trading opens when exactly this much USDC is in. -/
  target : Nat
  /-- After opening, no deposit may bring the pool above this. -/
  cap : Nat
  /-- How long a deposit after opening, and an exit, wait. In slots. -/
  wait : Nat
  /-- How long a ready request stays valid. Without an end, a ready exit is a free option on the price. -/
  window : Nat
  /-- The most the engine's price may differ from the feed when shares are priced. -/
  maxGap : Nat
  /-- The oldest price, of the engine and of the feed, that shares are priced with. The engine itself does not ask for
      a young price when money comes in. Found by the test on the real programs (sim/flow.ts). -/
  maxAge : Nat

/-- A deposit made after opening. It waits, then gets shares at the LATER price. -/
structure Join where
  amount : Nat
  /-- The fewest shares the depositor accepts. Otherwise the money comes back. -/
  atLeast : Nat
  ready : Nat
deriving DecidableEq

/-- All USDC of deposits that wait. -/
def due : List Join → Nat
  | [] => 0
  | j :: js => j.amount + due js

structure Pool where
  isOpen : Bool := false
  /-- Shares on people's receipts. -/
  live : Nat := 0
  /-- Shares in an exit request that is not paid yet. They still carry gains and losses. -/
  queued : Nat := 0
  /-- USDC in the pool's own account: all deposits before opening, waiting deposits after. Traders cannot reach it. -/
  held : Nat := 0
  joins : List Join := []
  /-- USDC in the pool's engine portfolio: free, and locked behind open trades. -/
  free : Nat := 0
  locked : Nat := 0
  /-- What the engine insists must stay for the open trades. -/
  margin : Nat := 0
  /-- Gains of the pool that the market has not paid yet. -/
  owed : Nat := 0

def Pool.shares (s : Pool) : Nat := s.live + s.queued
/-- Realised money only. A gain that is not paid yet does not count, so a leaver can never take it from the rest. -/
def Pool.cash (s : Pool) : Nat := s.free + s.locked
/-- What a newcomer pays for: unpaid gains count. So a newcomer can never buy them for nothing. -/
def Pool.value (s : Pool) : Nat := s.cash + s.owed

/-- An exit request. -/
structure Ticket where
  shares : Nat
  ready : Nat

/-- What the pool reads about the price when it prices shares. -/
structure Price where
  /-- The market takes no new trades. Then no new deposit is priced. -/
  over : Bool
  /-- No position is left in the pool's portfolio. Then the pool is only cash, and no price can change what a share is
      worth. So a leaver needs no feed and no market: a dead feed, or a market account that is deleted after its end,
      cannot trap anybody. Found while scoping the program (sim/ending.ts). -/
  flat : Bool
  gap : Nat
  /-- Age of the older one of the engine's price and the feed's. -/
  age : Nat

/-! ## The six actions (set-up is the first: it writes `Settings` and an empty `Pool`) -/

/-- 2a. Deposit before opening: one share for one unit of USDC, at once. -/
def deposit (p : Settings) (s : Pool) (n : Nat) : Option Pool :=
  if s.isOpen = false ∧ 0 < n ∧ s.live + n ≤ p.target then
    some { s with live := s.live + n, held := s.held + n }
  else none

/-- 6a. Withdraw before opening: all of it back, at once. -/
def refund (s : Pool) (n : Nat) : Option Pool :=
  if s.isOpen = false ∧ 0 < n ∧ n ≤ s.live ∧ n ≤ s.held then
    some { s with live := s.live - n, held := s.held - n }
  else none

/-- 3. Open. Anybody, once, when the target is met. The money moves to the engine and the market maker goes live. -/
def openPool (p : Settings) (s : Pool) : Option Pool :=
  if s.isOpen = false ∧ 0 < s.live ∧ s.live = p.target then
    some { s with isOpen := true, free := s.free + s.held, held := 0 }
  else none

/-- 2b. Deposit after opening: the money waits in the pool's own account. No shares yet. -/
def join (p : Settings) (s : Pool) (n atLeast now : Nat) : Option Pool :=
  if s.isOpen = true ∧ 0 < n ∧ 0 < atLeast then
    some { s with held := s.held + n, joins := ⟨n, atLeast, now + p.wait⟩ :: s.joins }
  else none

/-- Shares for `n` units of USDC, rounded down. -/
def minted (s : Pool) (n : Nat) : Nat := n * s.shares / s.value

/-- 4. Settle a waiting deposit. ANYBODY may call it, so the depositor cannot pick the moment. -/
def settle (p : Settings) (s : Pool) (j : Join) (px : Price) (now : Nat) : Option Pool :=
  if s.isOpen = true ∧ j ∈ s.joins ∧ j.amount ≤ s.held ∧ j.ready ≤ now ∧ now ≤ j.ready + p.window ∧
      px.over = false ∧ px.gap ≤ p.maxGap ∧ px.age ≤ p.maxAge ∧ s.value + j.amount ≤ p.cap ∧
      0 < j.atLeast ∧ j.atLeast ≤ minted s j.amount then
    some { s with live := s.live + minted s j.amount, held := s.held - j.amount, joins := s.joins.erase j,
                  free := s.free + j.amount }
  else none

/-- 6b. Withdraw a deposit that was not settled in its window: all of it back. -/
def takeBack (p : Settings) (s : Pool) (j : Join) (now : Nat) : Option Pool :=
  if j ∈ s.joins ∧ j.amount ≤ s.held ∧ j.ready + p.window < now then
    some { s with held := s.held - j.amount, joins := s.joins.erase j }
  else none

/-- 5. Request an exit. The shares are set aside now and paid later. -/
def request (p : Settings) (s : Pool) (n now : Nat) : Option (Pool × Ticket) :=
  if s.isOpen = true ∧ 0 < n ∧ n ≤ s.live then
    some ({ s with live := s.live - n, queued := s.queued + n }, ⟨n, now + p.wait⟩)
  else none

/-- 5, again, on an old ticket: wait anew. -/
def renew (p : Settings) (t : Ticket) (now : Nat) : Ticket := { t with ready := now + p.wait }

/-- What `n` shares are paid. This is PAWL's `Redeem` formula without the 5% tax. -/
def payout (s : Pool) (n : Nat) : Nat := s.cash * n / s.shares

/-- 6c. Withdraw after opening: `n` of the ticket's shares. The last two amounts are the engine's own rule (Core Op 7).
    A part can be taken if open trades block the rest. -/
def exit (p : Settings) (s : Pool) (t : Ticket) (px : Price) (n now : Nat) : Option (Pool × Ticket × Nat) :=
  let pay := payout s n
  if s.isOpen = true ∧ 0 < n ∧ n ≤ t.shares ∧ n ≤ s.queued ∧ t.ready ≤ now ∧ now ≤ t.ready + p.window ∧
      (px.flat = true ∨ px.gap ≤ p.maxGap ∧ px.age ≤ p.maxAge) ∧ 0 < pay ∧ pay ≤ s.free ∧ s.margin ≤ s.cash - pay then
    some ({ s with queued := s.queued - n, free := s.free - pay }, { t with shares := t.shares - n }, pay)
  else none

/-! ## Any history: the six actions, and the engine doing whatever it likes -/

/-- Something our program does. -/
inductive Act (p : Settings) : Pool → Pool → Prop where
  | deposit {s s' : Pool} (n : Nat) (h : deposit p s n = some s') : Act p s s'
  | refund {s s' : Pool} (n : Nat) (h : refund s n = some s') : Act p s s'
  | openPool {s s' : Pool} (h : openPool p s = some s') : Act p s s'
  | join {s s' : Pool} (n atLeast now : Nat) (h : join p s n atLeast now = some s') : Act p s s'
  | settle {s s' : Pool} (j : Join) (px : Price) (now : Nat) (h : settle p s j px now = some s') : Act p s s'
  | takeBack {s s' : Pool} (j : Join) (now : Nat) (h : takeBack p s j now = some s') : Act p s s'
  | request {s s' : Pool} (n now : Nat) (t : Ticket) (h : request p s n now = some (s', t)) : Act p s s'
  | exit {s s' : Pool} (t t' : Ticket) (px : Price) (n now pay : Nat)
      (h : exit p s t px n now = some (s', t', pay)) : Act p s s'

inductive Step (p : Settings) : Pool → Pool → Prop where
  | act {s s' : Pool} (h : Act p s s') : Step p s s'
  /-- Trades, prices, fees, gifts. It cannot touch shares, the pool's own account or the opening. -/
  | engine (s : Pool) (free locked margin owed : Nat) :
      Step p s { s with free := free, locked := locked, margin := margin, owed := owed }

inductive Reached (p : Settings) : Pool → Prop where
  | setUp : Reached p {}
  | step {s s' : Pool} (r : Reached p s) (h : Step p s s') : Reached p s'

/-! ## Promises -/

theorem due_erase (j : Join) (js : List Join) (h : j ∈ js) : due (js.erase j) + j.amount = due js := by
  induction js with
  | nil => cases h
  | cons k ks ih =>
    by_cases e : k = j
    · subst e; simp [due]; omega
    · have hm : j ∈ ks := by
        cases h with
        | head => exact absurd rfl e
        | tail _ h => exact h
      have := ih hm
      rw [List.erase_cons_tail (by simpa using e)]
      simp only [due]; omega

/-- The pool's own account always holds what it should: every deposit before opening, every waiting one after. -/
def Backed (s : Pool) : Prop :=
  (s.isOpen = false → s.held = s.live ∧ s.joins = []) ∧ (s.isOpen = true → s.held = due s.joins)

theorem always_backed {p : Settings} {s : Pool} (r : Reached p s) : Backed s := by
  induction r with
  | setUp => exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩
  | step _ h ih =>
    obtain ⟨i1, i2⟩ := ih
    cases h with
    | engine a b c d => exact ⟨i1, i2⟩
    | act h =>
      cases h with
      | deposit n h =>
        unfold deposit at h; split at h
        · next c => cases h; have := i1 c.1; exact ⟨fun _ => ⟨by simp only; omega, this.2⟩, fun o => by simp [c.1] at o⟩
        · cases h
      | refund n h =>
        unfold refund at h; split at h
        · next c => cases h; have := i1 c.1; exact ⟨fun _ => ⟨by simp only; omega, this.2⟩, fun o => by simp [c.1] at o⟩
        · cases h
      | openPool h =>
        unfold openPool at h; split at h
        · next c => cases h; exact ⟨fun o => by simp at o, fun _ => by simp [(i1 c.1).2, due]⟩
        · cases h
      | join n m now h =>
        unfold join at h; split at h
        · next c => cases h; have := i2 c.1; exact ⟨fun o => by simp [c.1] at o, fun _ => by simp only [due]; omega⟩
        · cases h
      | settle j px now h =>
        unfold settle at h; split at h
        · next c =>
          cases h; have := i2 c.1; have := due_erase j _ c.2.1
          exact ⟨fun o => by simp [c.1] at o, fun _ => by simp only; omega⟩
        · cases h
      | takeBack j now h =>
        unfold takeBack at h; split at h
        · next c =>
          cases h
          refine ⟨fun o => ?_, fun o => ?_⟩
          · have := (i1 o).2; rw [this] at c; exact absurd c.1 List.not_mem_nil
          · have := i2 o; have := due_erase j _ c.1; simp only; omega
        · cases h
      | request n now t h =>
        unfold request at h; split at h
        · next c => cases h; exact ⟨fun o => by simp [c.1] at o, i2⟩
        · cases h
      | exit t t' px n now pay h =>
        unfold exit at h; simp only at h; split at h
        · cases h; exact ⟨i1, i2⟩
        · cases h

/-- **1. Before opening you can always leave with everything**, whatever anybody did. -/
theorem refund_always_works {p : Settings} {s : Pool} (r : Reached p s) (closed : s.isOpen = false)
    (n : Nat) (some_ : 0 < n) (yours : n ≤ s.live) : (refund s n).isSome := by
  have := ((always_backed r).1 closed).1
  unfold refund; rw [ite_eq_left ⟨closed, some_, yours, by omega⟩]; rfl

/-- **1b. A deposit that was not settled in time can always be taken back in full**, whatever traders won. -/
theorem waiting_deposit_comes_back {p : Settings} {s : Pool} (r : Reached p s) (j : Join) (now : Nat)
    (waiting : j ∈ s.joins) (late : j.ready + p.window < now) : (takeBack p s j now).isSome := by
  have hb := always_backed r
  have ho : s.isOpen = true := by
    cases h : s.isOpen with
    | true => rfl
    | false => rw [(hb.1 h).2] at waiting; exact absurd waiting List.not_mem_nil
  have := hb.2 ho; have := due_erase j _ waiting
  unfold takeBack; rw [ite_eq_left ⟨waiting, by omega, late⟩]; rfl

/-- **2. Trading opens only at the target.** -/
theorem opens_only_at_target {p : Settings} {s s' : Pool} (h : openPool p s = some s') : s.live = p.target := by
  unfold openPool at h; split at h
  · next c => exact c.2.2
  · cases h

/-- **4. A leaver never takes money from those who stay**: cash per share does not fall. Written without division.
    This is PAWL's `floor_monotone_non_decreasing` again. -/
theorem exit_never_hurts_the_rest {p : Settings} {s s' : Pool} {t t' : Ticket} {px : Price} {n now pay : Nat}
    (h : exit p s t px n now = some (s', t', pay)) : s.cash * s'.shares ≤ s'.cash * s.shares := by
  unfold exit at h; simp only at h; split at h
  · next c =>
    obtain ⟨-, -, -, hq, -, -, -, -, hf, -⟩ := c
    cases h
    have hp : payout s n * s.shares ≤ s.cash * n := Nat.div_mul_le_self _ _
    have h1 : ({ s with queued := s.queued - n, free := s.free - payout s n } : Pool).shares = s.shares - n := by
      simp only [Pool.shares]; omega
    have h2 : ({ s with queued := s.queued - n, free := s.free - payout s n } : Pool).cash
        = s.cash - payout s n := by
      simp only [Pool.cash]; omega
    rw [h1, h2, Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
    omega
  · cases h

/-- New shares never cost less than what they are worth, counted with or without unpaid gains. -/
theorem minted_is_paid_for (s : Pool) (n : Nat) :
    minted s n * s.value ≤ n * s.shares ∧ minted s n * s.cash ≤ n * s.shares := by
  have h : minted s n * s.value ≤ n * s.shares := Nat.div_mul_le_self _ _
  exact ⟨h, Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) h⟩

/-- **3. A newcomer never takes money from those who are in**: neither cash per share nor full value per share falls. -/
theorem deposit_never_hurts_the_rest {p : Settings} {s s' : Pool} {j : Join} {px : Price} {now : Nat}
    (h : settle p s j px now = some s') :
    s.cash * s'.shares ≤ s'.cash * s.shares ∧ s.value * s'.shares ≤ s'.value * s.shares := by
  unfold settle at h; split at h
  · cases h
    obtain ⟨h1, h2⟩ := minted_is_paid_for s j.amount
    have e1 : ∀ x, x * (s.shares + minted s j.amount) = x * s.shares + minted s j.amount * x := by
      intro x; rw [Nat.mul_add, Nat.mul_comm x (minted s j.amount)]
    have a1 : s.live + minted s j.amount + s.queued = s.shares + minted s j.amount := by simp only [Pool.shares]; omega
    have a2 : s.free + j.amount + s.locked = s.cash + j.amount := by simp only [Pool.cash]; omega
    have a3 : s.cash + j.amount + s.owed = s.value + j.amount := by simp only [Pool.value]; omega
    constructor
    · show s.cash * (s.live + minted s j.amount + s.queued) ≤ (s.free + j.amount + s.locked) * s.shares
      rw [a1, a2, e1, Nat.add_mul]; omega
    · show s.value * (s.live + minted s j.amount + s.queued) ≤ (s.free + j.amount + s.locked + s.owed) * s.shares
      rw [a1, a2, a3, e1, Nat.add_mul]; omega
  · cases h

/-- **3b. Going in and straight out never makes money.** -/
theorem in_and_out_never_profits {p : Settings} {s s' : Pool} {j : Join} {px : Price} {now : Nat}
    (h : settle p s j px now = some s') : payout s' (minted s j.amount) ≤ j.amount := by
  unfold settle at h; split at h
  · cases h
    have h2 := (minted_is_paid_for s j.amount).2
    unfold payout
    apply Nat.div_le_of_le_mul
    have a1 : s.live + minted s j.amount + s.queued = s.shares + minted s j.amount := by simp only [Pool.shares]; omega
    have a2 : s.free + j.amount + s.locked = s.cash + j.amount := by simp only [Pool.cash]; omega
    show (s.free + j.amount + s.locked) * minted s j.amount ≤ (s.live + minted s j.amount + s.queued) * j.amount
    rw [a1, a2, Nat.add_mul, Nat.add_mul, Nat.mul_comm s.cash, Nat.mul_comm s.shares,
      Nat.mul_comm (minted s j.amount) j.amount]
    omega
  · cases h

/-- **3c. A deposit is settled in its window, at a fair price, below the cap, for at least the shares asked for.** -/
theorem deposit_rules {p : Settings} {s s' : Pool} {j : Join} {px : Price} {now : Nat}
    (h : settle p s j px now = some s') :
    s'.live = s.live + minted s j.amount ∧ j.atLeast ≤ minted s j.amount ∧ s'.value ≤ p.cap ∧
      j.ready ≤ now ∧ now ≤ j.ready + p.window ∧ px.over = false ∧ px.gap ≤ p.maxGap ∧ px.age ≤ p.maxAge := by
  unfold settle at h; split at h
  · next c =>
    obtain ⟨-, -, -, h1, h2, h3, h4, h4', h5, -, h6⟩ := c
    cases h
    exact ⟨rfl, h6, by simp only [Pool.value, Pool.cash] at h5 ⊢; omega, h1, h2, h3, h4, h4'⟩
  · cases h

/-- **4b. After opening, NO action of our program lowers the cash per share**, and none closes the pool again.
    Only trading can. -/
theorem no_action_hurts_the_rest {p : Settings} {s s' : Pool} (h : Act p s s') (o : s.isOpen = true) :
    s'.isOpen = true ∧ s.cash * s'.shares ≤ s'.cash * s.shares := by
  cases h with
  | deposit n h => simp [deposit, o] at h
  | refund n h => simp [refund, o] at h
  | openPool h => simp [openPool, o] at h
  | join n m now h =>
    unfold join at h; split at h
    · cases h; exact ⟨o, Nat.le_refl _⟩
    · cases h
  | settle j px now h =>
    refine ⟨?_, (deposit_never_hurts_the_rest h).1⟩
    unfold settle at h; split at h
    · cases h; exact o
    · cases h
  | takeBack j now h =>
    unfold takeBack at h; split at h
    · cases h; exact ⟨o, Nat.le_refl _⟩
    · cases h
  | request n now t h =>
    unfold request at h; split at h
    · next c =>
      cases h; refine ⟨o, Nat.mul_le_mul_left _ ?_⟩
      simp only [Pool.shares]; omega
    · cases h
  | exit t t' px n now pay h =>
    refine ⟨?_, exit_never_hurts_the_rest h⟩
    unfold exit at h; simp only at h; split at h
    · cases h; exact o
    · cases h

/-- **5. An exit is paid exactly its formula, out of free money, and never early, late or at a wrong price.** -/
theorem exit_rules {p : Settings} {s s' : Pool} {t t' : Ticket} {px : Price} {n now pay : Nat}
    (h : exit p s t px n now = some (s', t', pay)) :
    pay = payout s n ∧ s'.free + pay = s.free ∧ t.ready ≤ now ∧ now ≤ t.ready + p.window ∧
      (px.flat = true ∨ px.gap ≤ p.maxGap ∧ px.age ≤ p.maxAge) := by
  unfold exit at h; simp only at h; split at h
  · next c =>
    obtain ⟨-, -, -, -, h1, h2, h3, -, hf, -⟩ := c
    cases h; exact ⟨rfl, by simp only; omega, h1, h2, h3⟩
  · cases h

/-- **6. Once the pool has no open trades, everybody who waited can leave**, whatever the price or the feed does,
    and the shares are worth at least one unit. -/
theorem exit_works_when_flat {p : Settings} {s : Pool} {t : Ticket} {px : Price} {n now : Nat}
    (o : s.isOpen = true) (some_ : 0 < n) (yours : n ≤ t.shares) (queued : n ≤ s.queued)
    (ready : t.ready ≤ now) (inTime : now ≤ t.ready + p.window) (price : px.flat = true ∨ px.gap ≤ p.maxGap ∧ px.age ≤ p.maxAge)
    (worth : 0 < payout s n) (flat : s.locked = 0 ∧ s.margin = 0) : (exit p s t px n now).isSome := by
  have hle : payout s n ≤ s.cash := by
    unfold payout
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm s.shares]
    exact Nat.mul_le_mul_left _ (by simp only [Pool.shares]; omega)
  have hc : s.cash = s.free := by simp [Pool.cash, flat.1]
  unfold exit; simp only
  rw [ite_eq_left ⟨o, some_, yours, queued, ready, inTime, price, worth, by omega, by omega⟩]; rfl

/-- **6b. A dead feed cannot trap money.** With no position left, a ready exit works at any price, of any age. -/
theorem dead_feed_traps_nobody {p : Settings} {s : Pool} {t : Ticket} {n now : Nat} (over : Bool) (gap age : Nat)
    (o : s.isOpen = true) (some_ : 0 < n) (yours : n ≤ t.shares) (queued : n ≤ s.queued)
    (ready : t.ready ≤ now) (inTime : now ≤ t.ready + p.window) (worth : 0 < payout s n)
    (flat : s.locked = 0 ∧ s.margin = 0) : (exit p s t ⟨over, true, gap, age⟩ n now).isSome :=
  exit_works_when_flat o some_ yours queued ready inTime (.inl rfl) worth flat

/-- **7. The last one out gets all that is left.** Nothing stays behind in the pool. -/
theorem last_one_out_gets_the_rest (s : Pool) (h : 0 < s.shares) : payout s s.shares = s.cash :=
  Nat.mul_div_cancel _ h

/-- **8. PAWL: burning supply never lowers the floor** `backing / supply`, and raises it if the vault holds anything.
    The auction burns PAWL and touches no SOL. -/
theorem burn_raises_pawl_floor (backing supply burned : Nat) (h : burned ≤ supply) :
    backing * (supply - burned) ≤ backing * supply ∧
    (0 < backing → 0 < burned → backing * (supply - burned) < backing * supply) :=
  ⟨Nat.mul_le_mul_left _ (by omega), fun hb h0 => Nat.mul_lt_mul_of_pos_left (by omega) hb⟩

/-! ## Examples. The numbers are only there to run the model. They are not proposed settings. -/

def demo : Settings := { target := 100, cap := 150, wait := 10, window := 5, maxGap := 1, maxAge := 3 }
def opened : Pool := { isOpen := true, live := 100, free := 100 }
def queue30 : Pool := { opened with live := 70, queued := 30 }

#guard (deposit demo {} 101).isNone                      -- over the target
#guard (openPool demo { live := 99, held := 99 }).isNone  -- not full yet
#guard ((openPool demo { live := 100, held := 100 }).map (·.free)) == some 100
-- after opening a deposit waits, then gets shares at the later price
def joined : Pool := { opened with held := 40, joins := [⟨40, 1, 10⟩] }
#guard (deposit demo opened 1).isNone
#guard ((join demo opened 40 1 0).map (·.live)) == some 100
#guard (settle demo joined ⟨40, 1, 10⟩ ⟨false, false, 0, 0⟩ 9).isNone
#guard ((settle demo joined ⟨40, 1, 10⟩ ⟨false, false, 0, 0⟩ 10).map (·.live)) == some 140
-- the pool is owed 100 that is not paid yet: the newcomer gets half the shares, not a slice of that gain for free
#guard ((settle { demo with cap := 500 } { joined with owed := 100 } ⟨40, 1, 10⟩ ⟨false, false, 0, 0⟩ 10).map (·.live)) == some 120
#guard (settle demo { joined with owed := 100 } ⟨40, 1, 10⟩ ⟨false, false, 0, 0⟩ 10).isNone     -- over the cap
#guard (settle demo joined ⟨40, 1, 10⟩ ⟨true, false, 0, 0⟩ 10).isNone                            -- the market is over
#guard (settle demo joined ⟨40, 1, 10⟩ ⟨false, false, 0, 4⟩ 10).isNone                         -- price is old
#guard (takeBack demo joined ⟨40, 1, 10⟩ 15).isNone                                    -- still in its window
#guard ((takeBack demo { joined with free := 0 } ⟨40, 1, 10⟩ 16).map (·.held)) == some 0  -- back, though traders won all
#guard (exit demo queue30 ⟨30, 10⟩ ⟨false, false, 0, 0⟩ 30 9).isNone    -- too early
#guard (exit demo queue30 ⟨30, 10⟩ ⟨false, false, 0, 0⟩ 30 16).isNone   -- too late, renew
#guard (exit demo queue30 ⟨30, 10⟩ ⟨false, false, 2, 0⟩ 30 10).isNone   -- price lags the feed
#guard (exit demo queue30 ⟨30, 10⟩ ⟨false, false, 0, 4⟩ 30 10).isNone   -- price is old
#guard (exit demo queue30 ⟨30, 10⟩ ⟨true, true, 9, 99⟩ 30 10).isSome    -- no trades left: a dead feed traps nobody
#guard (exit demo queue30 ⟨30, 10⟩ ⟨true, false, 9, 99⟩ 30 10).isNone   -- trades left: end them first
#guard ((exit demo queue30 ⟨30, 10⟩ ⟨false, false, 0, 0⟩ 30 10).map (·.2.2)) == some 30
-- the pool lost half while the exit waited: the leaver shares the loss
#guard ((exit demo { queue30 with free := 50 } ⟨30, 10⟩ ⟨false, false, 0, 0⟩ 30 10).map (·.2.2)) == some 15
-- KNOWN LIMIT: open trades need 90 to stay, so 30 cannot leave yet, but 10 can
#guard (exit demo { queue30 with margin := 90 } ⟨30, 10⟩ ⟨false, false, 0, 0⟩ 30 10).isNone
#guard ((exit demo { queue30 with margin := 90 } ⟨30, 10⟩ ⟨false, false, 0, 0⟩ 10 10).map (·.2.2)) == some 10

#print axioms always_backed
#print axioms refund_always_works
#print axioms waiting_deposit_comes_back
#print axioms opens_only_at_target
#print axioms deposit_never_hurts_the_rest
#print axioms in_and_out_never_profits
#print axioms deposit_rules
#print axioms exit_never_hurts_the_rest
#print axioms no_action_hurts_the_rest
#print axioms exit_rules
#print axioms exit_works_when_flat
#print axioms dead_feed_traps_nobody
#print axioms last_one_out_gets_the_rest
#print axioms burn_raises_pawl_floor

end Pawlcolator
