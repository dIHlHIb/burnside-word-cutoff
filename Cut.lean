import Std
/- Copyright 2026 dIHlHIb. MIT.
   All indices start at 0. Row 0 contains the empty partition. -/
namespace Median

def row : Nat → List Nat
  | 0 => [1]
  | n+1 =>
    let r := row n
    0 :: (List.range (n+1)).map (fun i => r[i]! + (i+1) * r[i+1]?.getD 0)

def bell (n : Nat) := (row n).sum

def takeLeft : List Nat → Nat → List Nat
  | [], _ => []
  | x::xs, a => min a x :: takeLeft xs (a-x)

def left (n : Nat) := takeLeft (row n) (bell n / 2)

def fac : Nat → Nat
  | 0 => 1
  | i+1 => (i+1) * fac i

def der : Nat → Nat
  | 0 => 1
  | 1 => 0
  | i+2 => (i+1) * (der (i+1) + der i)

-- Each recursive call consumes one factor of the falling factorial.
def label : Nat → List Nat → Nat
  | _, [] => 0
  | f, x::xs => x + f * label (f-1) xs

-- Store a fraction as (numerator, denominator), without reduction.
def plus (a b : Nat × Nat) : Nat × Nat :=
  (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

def term (n k f : Nat) : Nat × Nat :=
  let u := label f (left n)
  (der (k-f) * u * (f^n - u), fac (k-f) * fac f * f^n)

def cut (n k : Nat) : Nat × Nat :=
  ((List.range k).map (fun i => term n k (i+1))).foldr plus (0,1)

def valid (n k : Nat) : Bool :=
  (List.range k).all fun i =>
    let f := i+1
    label f (left n) ≤ f^n && label f (row n) == f^n && 0 < (term n k f).2

set_option maxRecDepth 4000
set_option maxHeartbeats 800000
theorem split13 :
    bell 12 = 4213597 ∧ bell 13 = 27644437 ∧
    left 13 = [0,1,4095,261625,2532530,7508501,3515466,0,0,0,0,0,0,0] ∧
    valid 13 13 = true := by decide +kernel

theorem failure13 :
    let c := cut 13 13
    0 < c.2 ∧ bell 12 * c.2 < c.1 ∧
    10485 * bell 12 * c.2 < 10000 * c.1 ∧
    10000 * c.1 < 10486 * bell 12 * c.2 := by decide +kernel

#print axioms split13
#print axioms failure13
end Median

namespace Median

-- Valid cuts for n ≤ k ≤ 15. The extra margins are for a tail estimate
-- at k ≥ 15. A zero suffix excludes any left class above six blocks.
def test (n k : Nat) : Bool :=
  let c := cut n k
  let b := bell (n-1)
  valid n k && 0 < c.2 && ((left n).drop 7).all (· == 0) &&
  (bell n / 2 ≤ 13 * b) &&
  if n == 13 then 104 * b * c.2 < 100 * c.1
  else 100 * c.1 < 98 * b * c.2

set_option maxRecDepth 4000
set_option maxHeartbeats 1400000
theorem grid (n k : Nat) (hn : 6 ≤ n) (hu : n ≤ 13)
    (hk : n ≤ k) (ht : k ≤ 15) : test n k = true := by
  have cert : ((List.range 8).all fun i =>
    (List.range (10-i)).all fun t => test (6+i) (6+i+t)) = true := by decide +kernel
  have hi := List.all_eq_true.mp cert (n-6) (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp hi (k-n) (List.mem_range.mpr (by omega))
  rwa [show 6 + (n-6) = n by omega, show n + (k-n) = k by omega] at h

#print axioms grid

-- The other side of the greedy split.
def rest : List Nat → Nat → List Nat
  | [], _ => []
  | x::xs, a => (x-a) :: rest xs (a-x)

theorem complement (f : Nat) (xs : List Nat) (a : Nat) :
    label f (takeLeft xs a) + label f (rest xs a) = label f xs := by
  induction xs generalizing f a with
  | nil => rfl
  | cons x xs ih =>
    simp only [takeLeft, rest, label]
    rw [Nat.add_add_add_comm, ← Nat.mul_add, ih, show min a x + (x-a) = x by omega]

-- Sum a function of (f)_i once per partition in class i. The
-- accumulator a starts at 1 and is multiplied by f, f-1, ... .
def tally (w : Nat → Nat) : Nat → Nat → List Nat → Nat
  | _, _, [] => 0
  | f, a, x::xs => x * w a + tally w (f-1) (a*f) xs

theorem linear (f a : Nat) (xs : List Nat) (c : Nat) :
    tally (fun t => c*t) f a xs = c*a*label f xs := by
  induction xs generalizing f a with
  | nil => simp [label, tally]
  | cons x xs ih =>
    simp only [tally, label, ih, Nat.mul_add]
    rw [Nat.mul_comm x, ← Nat.mul_assoc c a f, Nat.mul_assoc (c*a)]

-- Stationary pair counting gives a common denominator for each f.
-- Sum the individual partition entries on opposite sides of the cut.
def rectangle (f c : Nat) (xs ys : List Nat) :=
  tally (fun a => tally (fun b => c*a*b) f 1 ys) f 1 xs

theorem factor (f c : Nat) (xs ys : List Nat) :
    rectangle f c xs ys = c * label f xs * label f ys := by
  have e : (fun a => tally (fun b => c*a*b) f 1 ys) =
      (fun a => c * label f ys * a) := by
    funext a
    rw [linear, Nat.mul_one, Nat.mul_right_comm]
  unfold rectangle
  rw [e, linear, Nat.mul_one, Nat.mul_right_comm]

def pairTerm (n k f : Nat) : Nat × Nat :=
  (rectangle f (der (k-f)) (left n) (rest (row n) (bell n / 2)),
   fac (k-f) * fac f * f^n)

def pairCut (n k : Nat) : Nat × Nat :=
  ((List.range k).map (fun i => pairTerm n k (i+1))).foldr plus (0,1)

theorem reduce_pairs (n k : Nat) (ok : valid n k = true) : pairCut n k = cut n k := by
  unfold pairCut cut
  congr 1
  apply List.map_congr_left
  intro i hi
  have test := List.all_eq_true.mp ok i hi
  simp only [Bool.and_eq_true, beq_iff_eq] at test
  have whole : label (i+1) (row n) = (i+1)^n := test.1.2
  have h := complement (i+1) (row n) (bell n / 2)
  rw [whole] at h
  dsimp only [pairTerm, term, left]
  rw [factor, show (i+1)^n - label (i+1) (takeLeft (row n) (bell n / 2)) =
    label (i+1) (rest (row n) (bell n / 2)) by omega]

theorem pair_failure13 : 0 < (pairCut 13 13).2 ∧
    bell 12 * (pairCut 13 13).2 < (pairCut 13 13).1 := by
  rw [reduce_pairs 13 13 split13.2.2.2]
  exact ⟨failure13.1, failure13.2.1⟩

#print axioms reduce_pairs
#print axioms pair_failure13
end Median
