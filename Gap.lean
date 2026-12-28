import Std
/- Copyright 2026 dIHlHIb. MIT.
   The finite, two-stage contraction argument. All scalar laws and
   moment estimates are explicit parameters. No numerical eigenvalues. -/
namespace Gap

-- Only the following laws for addition and order are needed for averaging.
class Line (R : Type) extends LE R, Add R, Zero R where
  refl (x : R) : x ≤ x
  trans {x y z : R} : x ≤ y → y ≤ z → x ≤ z
  assoc (x y z : R) : (x + y) + z = x + (y + z)
  comm (x y : R) : x + y = y + x
  right (x : R) : x + 0 = x
  combine {x y z t : R} : x ≤ y → z ≤ t → x + z ≤ y + t
  cancel {x y z : R} : x + z ≤ y + z → x ≤ y

open Line
variable {R : Type} [Line R]

-- A joint law can be any positive normalized linear average on its
-- outcome space. One may take finite weighted sums throughout.
structure Law (Ω R : Type) [Line R] where
  E : (Ω → R) → R
  const (v : R) : E (fun _ => v) = v
  plus (u v : Ω → R) : E (fun x => u x + v x) = E u + E v
  mono {u v : Ω → R} : (∀ x, u x ≤ v x) → E u ≤ E v

variable {Ω : Type}

theorem average (p : Law Ω R) (u v s t : Ω → R)
    (h : ∀ x, u x + v x ≤ s x + t x) : p.E u + p.E v ≤ p.E s + p.E t := by
  rw [← p.plus, ← p.plus]
  exact p.mono h

-- Edges a,...,a+l-1, including the empty interval.
def span (v : Nat → R) (a : Nat) : Nat → R
  | 0 => 0
  | l+1 => span v a l + v (a+l)

def copies (d : R) := span (fun _ => d) 0
def tri (d : R) := span (copies d) 0

theorem join (v : Nat → R) (a l : Nat) :
    span v 0 (a+l) = span v 0 a + span v a l := by
  induction l with
  | zero => exact (right _).symm
  | succ l ih =>
    rw [Nat.add_succ, span, ih, Nat.zero_add, span, assoc]

theorem swap (a b c d : R) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [assoc, ← assoc b, comm b c, assoc c, assoc]

-- Telescope the local bound, keeping the first-order correction on
-- the left and the nonnegative Taylor remainder on the right.
theorem climb (u err : Nat → R) (d b : R) (a l : Nat)
    (step : ∀ t, a ≤ t → t < a+l →
      u (t+1) + copies d t ≤ u t + ((b+d) + err t)) :
    u (a+l) + span (copies d) a l ≤
    u a + (span (fun _ => b+d) a l + span err a l) := by
  induction l with
  | zero => simp only [Nat.add_zero, span, right, refl]
  | succ l ih =>
    let T := span (copies d) a l
    let v := (b+d) + err (a+l)
    have h := combine (step (a+l) (by omega) (by omega)) (refl T)
    have g := combine (ih (fun t ha ht => step t ha (by omega))) (refl v)
    change (u (a+l+1) + copies d (a+l)) + T ≤ (u (a+l) + v) + T at h
    rw [assoc, comm _ T, assoc (u (a+l)), comm v T, ← assoc (u (a+l))] at h
    rw [Nat.add_succ, span, span, span,
      swap (span (fun _ => b+d) a l) (b+d), ← assoc (u a)]
    exact trans h g

abbrev Op (R : Type) := (Nat → R) → Nat → R

structure Up (U : Op R) (j k : Nat) (Ω : Type) where
  law : Law Ω R
  y : Ω → Nat
  y' : Ω → Nat
  jump : Ω → Nat
  link (x : Ω) : y x + jump x = y' x + 1
  bound (x : Ω) : j + y x + jump x ≤ k
  first (u : Nat → R) : law.E (fun x => u (j + y x)) = U u j
  next (u : Nat → R) : law.E (fun x => u (j + (y x + jump x))) = U u (j+1)

variable {j k n f : Nat} {U D : Op R}

-- The mean of the sum of the offsets of the crossed edges is one
-- (times d). At the upper boundary d = 0, so the same identity holds.
theorem offsets (p : Up U j k Ω) (d : R)
    (one : p.law.E (fun x => copies d (p.y' x)) = d)
    (two : p.law.E (fun x => tri d (p.y' x)) = p.law.E (fun x => tri d (p.y x))) :
    d ≤ p.law.E (fun x => span (copies d) (p.y x) (p.jump x)) := by
  have h (x : Ω) :
      tri d (p.y' x) + copies d (p.y' x) =
      tri d (p.y x) + span (copies d) (p.y x) (p.jump x) := by
    unfold tri
    rw [← join, p.link, span, Nat.zero_add]
  have e := average p.law (fun x => tri d (p.y' x)) (fun x => copies d (p.y' x))
    (fun x => tri d (p.y x)) (fun x => span (copies d) (p.y x) (p.jump x))
    (fun x => by rw [h x]; exact refl _)
  rw [two, one, comm, comm (p.law.E (fun x => tri d (p.y x)))] at e
  exact cancel e

structure UpBounds (p : Up U j k Ω) (z : Nat → R) (target : R) where
  d : R
  b : R
  err : Nat → R
  one : p.law.E (fun x => copies d (p.y' x)) = d
  two : p.law.E (fun x => tri d (p.y' x)) = p.law.E (fun x => tri d (p.y x))
  mass : p.law.E (fun x => span (fun _ => b+d) (p.y x) (p.jump x)) ≤ b+d
  budget : b + p.law.E (fun x => span err (p.y x) (p.jump x)) ≤ target
  tangent (t : Nat) : j+t < k → z (j+t) + copies d t ≤ (b+d) + err t

theorem push (p : Up U j k Ω) {z : Nat → R} {target : R}
    (a : UpBounds p z target) (u : Nat → R)
    (h : ∀ i, j ≤ i → i < k → u (i+1) ≤ u i + z i) :
    U u (j+1) ≤ U u j + target := by
  have q (x : Ω) := climb (fun t => u (j+t)) a.err a.d a.b (p.y x) (p.jump x)
    (fun t _ ht => by
      have r : j+t < k := by have := p.bound x; omega
      have w := combine (h (j+t) (by omega) r) (refl (copies a.d t))
      rw [assoc] at w
      exact trans w (combine (refl _) (a.tangent t r)))
  have s := average p.law (fun x => u (j+(p.y x + p.jump x)))
    (fun x => span (copies a.d) (p.y x) (p.jump x)) (fun x => u (j+p.y x))
    (fun x => span (fun _ => a.b+a.d) (p.y x) (p.jump x) + span a.err (p.y x) (p.jump x)) q
  rw [p.next, p.first, p.law.plus] at s
  have g := trans (combine (refl _) (offsets p a.d a.one a.two)) s
  have v := combine a.mass (refl (p.law.E (fun x => span a.err (p.y x) (p.jump x))))
  rw [assoc a.b, comm a.d, ← assoc a.b] at v
  have t := trans g (combine (refl _) (trans v (combine a.budget (refl _))))
  rw [← assoc (U u j)] at t
  exact cancel t
end Gap

namespace Gap
open Line
variable {R Ω : Type} [Line R] {j k n f : Nat} {U D : Op R}

structure Down (D : Op R) (f n : Nat) (Ω : Type) where
  law : Law Ω R
  x : Ω → Nat
  z : Ω → Nat
  low (o : Ω) : 1 ≤ x o
  size (o : Ω) : x o ≤ f
  high (o : Ω) : z o ≤ n
  band (o : Ω) : x o ≤ z o ∧ z o ≤ x o + 1
  first (u : Nat → R) : law.E (fun o => u (x o)) = D u f
  next (u : Nat → R) : law.E (fun o => u (z o)) = D u (f+1)

-- On a tie, credit w(f) for the full edge that was lost.
def loss (p : Down D f n Ω) (w : Nat → R) (o : Ω) :=
  if p.z o = p.x o then w f else 0

-- The tangent below the flattening point has coefficient e. Above
-- it take e = 0 and bound the remaining error by the same tail estimate.
structure DownBounds (p : Down D f n Ω) (w : Nat → R) (target : R) where
  e : R
  rem : Ω → R
  tangent (o : Ω) : w (p.x o) ≤ w f + (copies e (f-p.x o) + rem o)
  drift : w f + (p.law.E (fun o => copies e (f-p.x o)) + p.law.E rem)
        ≤ target + p.law.E (loss p w)

def Slopes (n : Nat) (u w : Nat → R) : Prop :=
  ∀ i, 1 ≤ i → i < n → u (i+1) ≤ u i + w i

theorem pull (p : Down D f n Ω) {w u : Nat → R} {target : R}
    (a : DownBounds p w target) (dec : ∀ i l, i ≤ l → w l ≤ w i)
    (h : Slopes n u w) : D u (f+1) ≤ D u f + target := by
  have localStep (o : Ω) : u (p.z o) + loss p w o ≤ u (p.x o) + w (p.x o) := by
    unfold loss
    by_cases he : p.z o = p.x o
    · rw [if_pos he, he]
      exact combine (refl _) (dec _ _ (p.size o))
    · have hb := p.band o
      have hn := p.high o
      rw [if_neg he, right, show p.z o = p.x o + 1 by omega]
      exact h _ (p.low o) (by omega)
  have r := average p.law (fun o => u (p.z o)) (loss p w) (fun o => u (p.x o))
    (fun o => w (p.x o)) localStep
  rw [p.next, p.first] at r
  have v : p.law.E (fun o => w (p.x o)) ≤
      p.law.E (fun o => w f + (copies a.e (f-p.x o) + a.rem o)) :=
    p.law.mono a.tangent
  rw [p.law.plus, p.law.const, p.law.plus] at v
  have t := trans r (combine (refl _) (trans v a.drift))
  rw [← assoc] at t
  exact cancel t

-- The two couplings need only exist separately on each input edge.
-- The laws may have different outcome spaces.
structure Estimates (n k : Nat) (U D : Op R) (w z target : Nat → R) where
  dec : ∀ i l, i ≤ l → w l ≤ w i
  down (f : Nat) : 1 ≤ f → f < k →
    Σ Ω : Type, Σ p : Down D f n Ω, DownBounds p w (z f)
  up (j : Nat) : 1 ≤ j → j < n →
    Σ Ω : Type, Σ p : Up U j k Ω, UpBounds p z (target j)

theorem contract {w z target u : Nat → R}
    (a : Estimates n k U D w z target) (h : Slopes n u w) :
    Slopes n (U (D u)) target := by
  intro i hi hn
  obtain ⟨_, p, b⟩ := a.up i hi hn
  apply push p b
  intro l hl hk
  obtain ⟨_, q, c⟩ := a.down l (by omega) hk
  exact pull q c a.dec h

-- Scale and orient a nonconstant real eigenfunction so a maximal
-- positive edge has slope 1. The scalar laws below are distributivity
-- and cancellation against the strictly positive edge lengths.
theorem eigen_bound [Mul R] {w z u : Nat → R} {lam ρ : R}
    (dist : ∀ a b c : R, a*(b+c) = a*b + a*c)
    (positive : ∀ i, 1 ≤ i → i < n → ∀ a b : R, a*w i ≤ b*w i → a ≤ b)
    (a : Estimates n k U D w z (fun i => ρ*w i))
    (eig : ∀ i, 1 ≤ i → i ≤ n → U (D u) i = lam * u i)
    (h : Slopes n u w) (touch : ∃ i, 1 ≤ i ∧ i < n ∧ u (i+1) = u i + w i) :
    lam ≤ ρ := by
  obtain ⟨i, hi, hn, eq⟩ := touch
  have r := contract a h i hi hn
  rw [eig (i+1) (by omega) hn, eig i hi (by omega), eq, dist, comm, comm (lam * u i)] at r
  exact positive i hi hn _ _ (cancel r)

#print axioms offsets
#print axioms contract
#print axioms eigen_bound
end Gap

-- Adjacent pools of f and f+1 boxes. A common uniform draw
-- u in [0,f(f+1)) realizes these two integer thresholds.
namespace Boxes
def small (f x : Nat) := (f-x)*(f+1)
def large (f x : Nat) := (f+1-x)*f
def step (h : Nat → Nat) (x u : Nat) := x + if u < h x then 1 else 0

theorem equal_count (f x : Nat) (hx : x ≤ f) : large f x = small f x + x := by
  unfold large small
  rw [show f+1-x = f-x+1 by omega, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
  omega

theorem adjacent (f x : Nat) :
    large f (x+1) + (f-x) = small f x := by
  unfold large small
  rw [Nat.add_sub_add_right, Nat.mul_add, Nat.mul_one]

theorem band_step (f x y u : Nat) (hx : x ≤ f) (h : x ≤ y ∧ y ≤ x+1) :
    let a := step (small f) x u
    let b := step (large f) y u
    a ≤ f ∧ a ≤ b ∧ b ≤ a+1 := by
  have cap : step (small f) x u ≤ f := by
    by_cases e : x = f
    · simp [e, step, small]
    · unfold step; split <;> omega
  refine ⟨cap, ?_⟩
  rcases (show y = x ∨ y = x+1 by omega) with he|he
  · subst y; unfold step; rw [equal_count f x hx]; split <;> split <;> omega
  · subst y; have := adjacent f x; unfold step; split <;> split <;> omega

theorem path (f : Nat) (us : List Nat) (x y : Nat) (hx : x ≤ f)
    (h : x ≤ y ∧ y ≤ x+1) :
    let a := us.foldl (step (small f)) x
    let b := us.foldl (step (large f)) y
    a ≤ f ∧ a ≤ b ∧ b ≤ a+1 := by
  induction us generalizing x y with
  | nil => exact ⟨hx,h⟩
  | cons u us ih =>
    have r := band_step f x y u hx h
    exact ih _ _ r.1 r.2

theorem from_empty (f : Nat) (us : List Nat) :
    let a := us.foldl (step (small f)) 0
    let b := us.foldl (step (large f)) 0
    a ≤ f ∧ a ≤ b ∧ b ≤ a+1 :=
  path f us 0 0 (by omega) (by omega)

#print axioms equal_count
#print axioms from_empty
end Boxes
