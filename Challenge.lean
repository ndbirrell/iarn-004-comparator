import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Sqrt

/- Standalone comparison problem. The twelve holes below are questions.
   The corresponding proofs are in the separate module Bridge. -/
/-!
# IARN-004 • What pairwise tests miss in energy-constrained quantum communication

All public statements below use this specification. A single preparation
pair must work for every setting of a common implementation. Different
subsets of two settings may have different preparation pairs.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Readout
open Filter Topology Real
open scoped ComplexOrder
variable {Y J B S : Type}

-- The first summand represents one vacuum mode with receiver basis B.
-- The second represents excited modes S and the same receiver basis.
abbrev Basis (B S : Type) := B ⊕ (S × B)
abbrev Joint (B S : Type) := Matrix (Basis B S) (Basis B S) ℂ

def receiver (X : Joint B S) : Matrix B B ℂ :=
  Matrix.of fun i j => X (.inl i) (.inl j) + ∑' s, X (.inr (s,i)) (.inr (s,j))

def cost (X : Joint B S) : ℝ :=
  ∑' i : S × B, (X (.inr i) (.inr i)).re

def born (X E : Joint B S) : ℝ :=
  (∑' i, ∑' j, X i j * E j i).re

def source (e : ℝ) (X Z : Joint B S) : Prop :=
  X.PosSemidef ∧ HasSum (fun i => (X i i).re) 1 ∧
  Z.PosSemidef ∧ HasSum (fun i => (Z i i).re) 1 ∧
  receiver X = receiver Z ∧ cost X + cost Z ≤ 2*e

variable [Fintype J]

-- The state spaces may be infinite. Each outcome type is finite.
def common (e : ℝ) (P Q : Y → J → ℝ) : Prop :=
  ∃ (B S : Type) (_ : DecidableEq B) (_ : DecidableEq S)
    (X Z : Joint B S) (E : Y → J → Joint B S),
    source e X Z ∧ (∀ y j, (E y j).PosSemidef) ∧ (∀ y, ∑ j, E y j = 1) ∧
    (∀ y j, P y j = born X (E y j)) ∧ (∀ y j, Q y j = born Z (E y j))

def passes (e : ℝ) (P Q : Y → J → ℝ) : Prop :=
  ∀ i j : Y, common e (fun b : Bool => P (if b then i else j))
                       (fun b : Bool => Q (if b then i else j))

-- The radius r and imbalance t are chosen before the setting y.
def certificate (e : ℝ) (P Q : Y → J → ℝ) : Prop :=
  ∃ r t : ℝ, |t| ≤ r ∧ r ≤ e ∧ ∀ y,
    (∀ j, 0 ≤ P y j) ∧ (∀ j, 0 ≤ Q y j) ∧
    (∑ j, P y j) = 1 ∧ (∑ j, Q y j) = 1 ∧
    ∃ p q : J → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ P y j) ∧
      (∀ j, 0 ≤ q j ∧ q j ≤ Q y j) ∧
      (∑ j, p j) = 1-r+t ∧ (∑ j, q j) = 1-r-t ∧
      1-e-r-√(e^2-r^2) ≤ ∑ j, √(p j*q j)

-- An independent setting lottery and two bounded score tables.
def game [Fintype Y] (w : Y → ℝ) (U V : Y → J → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i j, |U i j| ≤ 1) ∧ (∀ i j, |V i j| ≤ 1)

def score [Fintype Y] (w : Y → ℝ) (U V P Q : Y → J → ℝ) : ℝ :=
  ∑ i, w i * ((∑ j, (U i j * P i j + V i j * Q i j))/2)

def levels [Fintype Y] (e : ℝ) (P Q : Y → J → ℝ) : Set ℝ :=
  {g | ∃ w U V, game w U V ∧ ∀ P' Q', common e P' Q' →
    g ≤ score w U V P Q - score w U V P' Q'}

def G (n : ℕ) (e : ℝ) : ℝ :=
  sSup {g | ∃ (Y : Type) (_ : Fintype Y) (P Q : Y → Fin n → ℝ),
    passes e P Q ∧ g ∈ levels e P Q}

-- The rational three-setting example, with inputs in physical order.
-- At setting 1 both the distributions and the two scores are exchanged.
namespace Example
abbrev V := Fin 3 → ℝ
def g : ℝ := 3/6250
def p : ℝ := 2096413431057/14295606173000
def q : ℝ := 29372205069769/71478030865000
def h : ℝ := 4352051/998905000
def K : ℝ := 409364271/499452500
def P : Fin 3 → V :=
  ![![1-(p-g)-0,p-g,0], ![q,1-q-0,0], ![1-(h-g/2)-K,h-g/2,K]]
def Q : Fin 3 → V :=
  ![![q,1-q-0,0], ![1-(p-g)-0,p-g,0], ![h-g/2,1-(h-g/2)-K,K]]
def P' : Fin 3 → V := ![![1-p-0,p,0], ![q,1-q-0,0], ![1-h-K,h,K]]
def Q' : Fin 3 → V := ![![q,1-q-0,0], ![1-p-0,p,0], ![h,1-h-K,K]]

def ma : ℝ := 124174592930300/696895585573843
def mc : ℝ := 448546399713243/696895585573843
def w : V := ![ma,ma,mc]
def x : ℝ := 5419613/7693522
def y : ℝ := 51/100
def z : ℝ := 17/100
def da : ℝ := 492951937/784739244
def dc : ℝ := 9711/3400
def R : V := ![x,1/y,1]
def T : V := ![z,1/z,1]
def U : Fin 3 → V := ![fun j => 1-(R j-x)/da, fun j => 1-(1/R j-y)/da,
                       fun j => 1-(T j-z)/dc]
def W : Fin 3 → V := ![fun j => 1-(1/R j-y)/da, fun j => 1-(R j-x)/da,
                       fun j => 1-(1/T j-z)/dc]
end Example

-- Exact constants. The scalar optimisation does not presume an optimiser.
def ec := √2 - 1
def shortfall (e : ℝ) := 1-(1+√2)*e
def price (h X Y : ℝ) :=
  ((1-h)*Y/(1-X)+(1+h)*X/(1-Y))/((1-h)*Y+(1+h)*X)
def coefficient (h X Y : ℝ) :=
  (X*Y)^2/(128*(4+2*√2)*(1+√(price h X Y))^2)
def C₂ : ℝ := (√2)^7 * sSup {z | ∃ h X Y : ℝ,
  (|h| < ec ∧ 0 < X ∧ X < 1 ∧ 0 < Y ∧ Y < 1) ∧ z = coefficient h X Y}
def C₃ : ℝ := ec/128

theorem mean_criterion {Y J : Type} [Fintype J] {e : ℝ} {P Q : Y → J → ℝ}
    (he : 0 ≤ e) (hc : e ≤ ec) :
    common e P Q ↔ certificate e P Q := by
  sorry

theorem binary_repair {Y : Type} [Fintype Y] {e : ℝ} {P Q : Y → Fin 2 → ℝ}
    (he : 0 ≤ e) (h : passes e P Q) :
    ∃ P' Q', common e P' Q' ∧
      ∀ w U V, game w U V → score w U V P Q - score w U V P' Q' < 0.000194 := by
  sorry

open Example

theorem ternary_game :
    passes (11/200) P Q ∧
    (P 0 2 = 0 ∧ Q 0 2 = 0 ∧ P 1 2 = 0 ∧ Q 1 2 = 0 ∧ ∀ j, 0 < P 2 j ∧ 0 < Q 2 j) ∧
    game w U W ∧
    (∀ P₀ Q₀, common (11/200) P₀ Q₀ →
      g ≤ score w U W P Q - score w U W P₀ Q₀) ∧
    common (11/200) P' Q' ∧
    (∀ a S T, game a S T → score a S T P Q - score a S T P' Q' ≤ g) := by
  sorry

theorem exact_gap : IsGreatest (levels (11/200) P Q) (3/6250) := by
  sorry

theorem no_source : ¬ common (11/200) P Q := by
  sorry

theorem binary_ceiling {e : ℝ} (he : 0 ≤ e) : G 2 e ≤ 0.000194 := by
  sorry

theorem ternary_floor : 3/6250 ≤ G 3 (11/200) := by
  sorry

theorem finite_separation {e : ℝ} (he : 0 ≤ e) :
    2 * G 2 e < G 3 (11/200) := by
  sorry

theorem constants_positive : 0 < C₂ ∧ 0 < C₃ := by
  sorry

theorem binary_limit :
    Tendsto (fun e => G 2 e / shortfall e ^ 7) (𝓝[<] ec) (𝓝 C₂) := by
  sorry

theorem cubic_limit {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun e => G n e / shortfall e ^ 3) (𝓝[<] ec) (𝓝 C₃) := by
  sorry

theorem varying_limit {N : ℝ → ℕ} (hn : ∀ᶠ e in 𝓝[<] ec, 3 ≤ N e) :
    Tendsto (fun e => G (N e) e / shortfall e ^ 3) (𝓝[<] ec) (𝓝 C₃) := by
  sorry

end Readout
end
