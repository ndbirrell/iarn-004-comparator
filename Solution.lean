import Light

/-! Verified solutions of the IARN-001 comparison targets. -/
set_option autoImplicit false
noncomputable section
namespace EnergyBit
open Matrix
open scoped ComplexOrder

abbrev Basis (B S : Type) := B ⊕ (S × B)
abbrev Joint (B S : Type) := Matrix (Basis B S) (Basis B S) ℂ
variable {B S J Y : Type}

-- Normal states on arbitrary coordinate sets. The partial trace includes the vacuum.
def marginal (X : Joint B S) : Matrix B B ℂ :=
  Matrix.of fun i j => X (.inl i) (.inl j) + ∑' s, X (.inr (s,i)) (.inr (s,j))

def inputs (e : ℝ) (X Z : Joint B S) : Prop :=
  X.PosSemidef ∧ HasSum (fun i => (X i i).re) 1 ∧
  Z.PosSemidef ∧ HasSum (fun i => (Z i i).re) 1 ∧
  marginal X = marginal Z ∧
  (∑' p : S × B, (X (.inr p) (.inr p)).re) ≤ e ∧
  (∑' p : S × B, (Z (.inr p) (.inr p)).re) ≤ e

def twoLevels (D : Matrix B B ℂ) : Prop :=
  ∀ b : Finset B, (D.submatrix (fun i : b => i.val) (fun i : b => i.val)).rank ≤ 2

def prob (X T : Joint B S) := (∑' i, ∑' j, X i j * T j i).re

def reduced [Fintype S] (X : Joint B S) : Matrix B B ℂ :=
  Matrix.of fun i j => X (.inl i) (.inl j) + ∑ s, X (.inr (s,i)) (.inr (s,j))

def finiteInputs [Fintype B] [Fintype S] (w : S → ℝ) (e : ℝ) (X Z : Joint B S) : Prop :=
  X.PosSemidef ∧ Z.PosSemidef ∧ X.trace = 1 ∧ Z.trace = 1 ∧ reduced X = reduced Z ∧
  (∑ p : S × B, w p.1 * (X (.inr p) (.inr p)).re) ≤ e ∧
  (∑ p : S × B, w p.1 * (Z (.inr p) (.inr p)).re) ≤ e

-- A qubit signal and n receiver levels. Effect T declares input zero.
abbrev Small (n : ℕ) := Joint (Fin n) Unit
def witness (n : ℕ) (e v : ℝ) : Prop :=
  ∃ X Z T : Small n, finiteInputs (fun _ => 1) e X Z ∧ T.PosSemidef ∧
    (1-T).PosSemidef ∧ ((X*T).trace.re + (Z*(1-T)).trace.re)/2 = v

-- A sharp score means both an attained value and an upper bound.
def unrestricted (e v : ℝ) : Prop :=
  witness 3 e v ∧
  ∀ {B S : Type} [DecidableEq B] [DecidableEq S] (X Z T : Joint B S),
    inputs e X Z → T.PosSemidef → (1-T).PosSemidef → (prob X T + prob Z (1-T))/2 ≤ v

def restricted (e v : ℝ) : Prop :=
  witness 2 e v ∧
  ∀ {B S : Type} [DecidableEq B] [DecidableEq S] (X Z T : Joint B S),
    inputs e X Z → T.PosSemidef → (1-T).PosSemidef → twoLevels (marginal X) →
    (prob X T + prob Z (1-T))/2 ≤ v

def d3 (e r : ℝ) :=
  r + Real.sqrt ((1-r)^2 - (1-e-r-Real.sqrt (e^2-r^2))^2)

def d2 (e r : ℝ) :=
  r/2 + Real.sqrt ((1-r/2)^2 - (Real.sqrt ((1-e)*(1-e-r))-Real.sqrt (e^2-r^2))^2)

def best (f : ℝ → ℝ → ℝ) (e r : ℝ) : Prop :=
  0 ≤ r ∧ r ≤ e ∧ ∀ t, 0 ≤ t → t ≤ e → f e t ≤ f e r

variable {e r W U : ℝ}

/- Connect plain conjunctions in the challenge to the solution's structures.
Nothing from this section occurs in the challenge statements. -/
open Light.Inf

private theorem pair_iff {X Z : Joint B S} :
    inputs e X Z ↔ Pair X Z e := by
  constructor
  · rintro ⟨a,b,c,d,h,f,g⟩
    exact ⟨⟨a,b⟩,⟨c,d⟩,h,f,g⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩,h,f,g⟩
    exact ⟨a,b,c,d,h,f,g⟩

private theorem finite_iff {n : ℕ} {v : ℝ} :
    witness n e v ↔ ∃ X Z T : Small n, Light.Density.Admissible X Z T e (fun _ => 1) ∧
      Light.Density.probability X Z T = v := by
  constructor
  · rintro ⟨X,Z,T,⟨a,b,c,d,h,f,g⟩,p,q,eq⟩
    exact ⟨X,Z,T,⟨a,b,c,d,p,q,h,fun _ => le_rfl,f,g⟩,eq⟩
  · rintro ⟨X,Z,T,h,eq⟩
    exact ⟨X,Z,T,⟨h.first,h.second,h.first_tr,h.second_tr,h.prior,h.capM,h.capN⟩,
      h.effect,h.complement,eq⟩

private theorem full_iff {v : ℝ} : unrestricted e v ↔ Wide3 e v := by
  constructor
  · rintro ⟨h,upper⟩
    refine ⟨finite_iff.mp h,?_⟩
    intro B S _ _ X Z T hh ht
    exact upper X Z T (pair_iff.mpr hh) ht.pos ht.other
  · rintro ⟨h,upper⟩
    refine ⟨finite_iff.mpr h,?_⟩
    intro B S _ _ X Z T hh p q
    exact upper X Z T (pair_iff.mp hh) ⟨p,q⟩

private theorem rank_iff {v : ℝ} : restricted e v ↔ Wide2 e v := by
  constructor
  · rintro ⟨h,upper⟩
    refine ⟨finite_iff.mp h,?_⟩
    intro B S _ _ X Z T hh ht r
    exact upper X Z T (pair_iff.mpr hh) ht.pos ht.other r
  · rintro ⟨h,upper⟩
    refine ⟨finite_iff.mpr h,?_⟩
    intro B S _ _ X Z T hh p q r
    exact upper X Z T (pair_iff.mp hh) ⟨p,q⟩ r

-- Theorem 1. These questions expressly include existence of the optimisers.
theorem three (he : 0 ≤ e) : ∃ v, unrestricted e v := by
  obtain ⟨v,h⟩ := three_levels he
  exact ⟨v,full_iff.mpr h⟩

theorem two (he : 0 ≤ e) : ∃ u, restricted e u := by
  obtain ⟨u,h⟩ := two_levels he
  exact ⟨u,rank_iff.mpr h⟩

theorem formula3 (he : 0 ≤ e) (hl : e ≤ Real.sqrt 2 - 1) (hr : best d3 e r) :
    unrestricted e ((1 + d3 e r)/2) := by
  exact full_iff.mpr (formula_three he hl hr)

theorem formula2 (he : 0 ≤ e) (hl : e ≤ 2*Real.sqrt 3 - 3) (hr : best d2 e r) :
    restricted e ((1 + d2 e r)/2) := by
  exact rank_iff.mpr (formula_two he hl hr)

theorem optimizer3 (he : 0 ≤ e) (hl : e < Real.sqrt 2 - 1) :
    (∃! t, best d3 e t) ∧ (0 < e → ∀ t, best d3 e t → 0 < t ∧ t < e) := by
  refine ⟨Light.three_unique_best he hl,?_⟩
  intro h t ht
  obtain ⟨a,b,_⟩ := Light.three_best_interior h hl ht
  exact ⟨a,b⟩

theorem optimizer2 (he : 0 ≤ e) (hl : e < 2*Real.sqrt 3 - 3) :
    (∃! t, best d2 e t) ∧ (0 < e → ∀ t, best d2 e t → 0 < t ∧ t < e) := by
  refine ⟨Light.two_unique_best he hl,?_⟩
  intro h t ht
  obtain ⟨a,b,_⟩ := Light.two_best_interior h hl ht
  exact ⟨a,b⟩

theorem thresholds (he : 0 ≤ e) :
    (unrestricted e 1 ↔ Real.sqrt 2 - 1 ≤ e) ∧
    (restricted e 1 ↔ 2*Real.sqrt 3 - 3 ≤ e) := by
  exact ⟨full_iff.trans (threshold_three he),rank_iff.trans (threshold_two he)⟩

theorem strict (he : 0 < e) (hl : e < 2*Real.sqrt 3 - 3) :
    ∃ u v, restricted e u ∧ unrestricted e v ∧ u < v := by
  obtain ⟨u,v,a,b,c⟩ := strict_gap he hl
  exact ⟨u,v,rank_iff.mpr a,full_iff.mpr b,c⟩

theorem quarter :
    unrestricted (1/4) (19/20) ∧ ∃ u, restricted (1/4) u ∧
    0.938085322226523572437192 < u ∧ u < 0.9380853222265235724371925 := by
  obtain ⟨a,u,b,c,d⟩ := quarter_values
  exact ⟨full_iff.mpr a,u,rank_iff.mpr b,c,d⟩

-- Theorem 2. Y is any set of settings. The preparation pair precedes every choice.
section
variable [Fintype J] {P Q : Y → J → ℝ}

def attainable (e : ℝ) (P Q : Y → J → ℝ) : Prop :=
  ∃ (B S : Type) (_ : DecidableEq B) (_ : DecidableEq S)
    (X Z : Joint B S) (T : Y → J → Joint B S),
    inputs e X Z ∧ (∀ y j, (T y j).PosSemidef) ∧ (∀ y, ∑ j, T y j = 1) ∧
    (∀ y j, P y j = prob X (T y j)) ∧ (∀ y j, Q y j = prob Z (T y j))

def retained (e r : ℝ) (P Q : J → ℝ) : Prop :=
  (∀ j, 0 ≤ P j) ∧ (∀ j, 0 ≤ Q j) ∧ (∑ j, P j) = 1 ∧ (∑ j, Q j) = 1 ∧
  ∃ p q : J → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ P j) ∧ (∀ j, 0 ≤ q j ∧ q j ≤ Q j) ∧
    (∑ j, p j) = 1-r ∧ (∑ j, q j) = 1-r ∧
    1-e-r-Real.sqrt (e^2-r^2) ≤ ∑ j, Real.sqrt (p j*q j)

private theorem laws_iff : attainable e P Q ↔ Laws e P Q := by
  constructor
  · rintro ⟨B,S,b,s,X,Z,T,h,p,q,x,z⟩
    exact ⟨B,S,b,s,X,Z,T,pair_iff.mp h,p,q,x,z⟩
  · rintro ⟨B,S,b,s,X,Z,T,h,p,q,x,z⟩
    exact ⟨B,S,b,s,X,Z,T,pair_iff.mpr h,p,q,x,z⟩

theorem common_pair (h : attainable e P Q) :
    ∃ (X Z : Small 3) (T : Y → J → Small 3),
      finiteInputs (fun _ => 1) e X Z ∧
      (∀ y j, (T y j).PosSemidef) ∧ (∀ y, ∑ j, T y j = 1) ∧
      (∀ y j, P y j = (X * T y j).trace.re) ∧
      (∀ y j, Q y j = (Z * T y j).trace.re) := by
  obtain ⟨X,Z,T,a,b,c,d,g,m,n,p,q,x,z⟩ :=
    Light.Density.many_matrices (laws_iff_small.mp (laws_iff.mp h))
  exact ⟨X,Z,T,⟨a,b,c,d,g,m,n⟩,p,q,x,z⟩

theorem criterion (he : 0 ≤ e) (hl : e ≤ Real.sqrt 2 - 1) :
    attainable e P Q ↔ ∃ r, 0 ≤ r ∧ r ≤ e ∧ ∀ y, retained e r (P y) (Q y) := by
  exact laws_iff.trans (laws_criterion he hl)

theorem all_laws (hl : Real.sqrt 2 - 1 ≤ e) :
    attainable e P Q ↔ ∀ y, (∀ j, 0 ≤ P y j) ∧ (∀ j, 0 ≤ Q y j) ∧
      (∑ j, P y j) = 1 ∧ (∑ j, Q y j) = 1 := by
  exact laws_iff.trans (laws_above hl)
end


-- One deterministic input. The other law is parametrised by q = P(0|1).
theorem deterministic (he : 0 ≤ e) (hl : e ≤ Real.sqrt 2 - 1)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    attainable e (fun _ : Unit => ![1,0]) (fun _ : Unit => ![q,1-q]) ↔
      ∃ r, 0 ≤ r ∧ r ≤ e ∧ (1-e-r-Real.sqrt (e^2-r^2))^2 ≤ (1-r)*q := by
  rw [criterion he hl]
  have he' : e < 1/2 := hl.trans_lt Light.threeLimit_bounds.2
  constructor
  · rintro ⟨r,hr,hu,h⟩
    obtain ⟨_,_,_,_,p,t,hp,ht,a,_,j⟩ := h ()
    have hz : p 1 = 0 := le_antisymm (hp 1).2 (hp 1).1
    have hw := (ht 0).1
    have hb : t 0 ≤ q := (ht 0).2
    rw [Fin.sum_univ_two,hz,add_zero] at a
    rw [Fin.sum_univ_two,hz,zero_mul,Real.sqrt_zero,add_zero,a] at j
    refine ⟨r,hr,hu,?_⟩
    have h0 : 0 ≤ 1-e-r-Real.sqrt (e^2-r^2) := Light.three_overlap he hl hr hu
    have hn : 0 ≤ 1-r := by linarith
    exact ((Real.le_sqrt h0 (mul_nonneg hn hw)).mp j).trans
      (mul_le_mul_of_nonneg_left hb hn)
  · rintro ⟨r,hr,hu,z⟩
    refine ⟨r,hr,hu,fun _ => ?_⟩
    let t := min q (1-r)
    have hn : 0 ≤ 1-r := by linarith
    have ht : 0 ≤ t := le_min hq hn
    have ht' : t ≤ 1-r := min_le_right _ _
    have hq0 : t ≤ q := min_le_left _ _
    have hq1 : q-r ≤ t := le_min (by linarith) (by linarith)
    refine ⟨?_,?_,?_,?_,![1-r,0],![t,1-r-t],?_,?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num <;> linarith
    · norm_num [Fin.sum_univ_two]
    · norm_num [Fin.sum_univ_two]
    · intro i; fin_cases i <;> constructor <;> norm_num <;> linarith
    · intro i; fin_cases i <;> constructor <;> norm_num <;> linarith
    · norm_num [Fin.sum_univ_two]
    · simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
      ring
    · simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
        zero_mul,Real.sqrt_zero,add_zero]
      by_cases h : q ≤ 1-r
      · unfold t
        rw [min_eq_left h]
        exact Real.le_sqrt_of_sq_le z
      · unfold t
        rw [min_eq_right (le_of_not_ge h),← pow_two,Real.sqrt_sq hn]
        linarith [Real.sqrt_nonneg (e^2-r^2)]

-- Corollary 8. false = forced guess, true = answer only without error.
-- g is the probability of guessing zero and w is the probability of answering.
def scores (e W U : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (P Q : Bool → K → ℝ) (g w : K → ℝ),
    attainable e P Q ∧ (∀ j, 0 ≤ g j ∧ g j ≤ 1) ∧
    (∀ j, 0 ≤ w j ∧ w j ≤ 1 ∧ (w j = 0 ∨ P true j = 0 ∨ Q true j = 0)) ∧
    (∑ j, (g j * P false j + (1-g j) * Q false j))/2 = W ∧
    (∑ j, w j * (P true j + Q true j))/2 = U

private theorem scores_iff : scores e W U ↔ Light.JointScores e W U := by
  constructor
  · rintro ⟨J,f,P,Q,g,w,h,a,b,c,d⟩
    exact ⟨J,f,P,Q,g,w,laws_iff.mp h,a,b,c,d⟩
  · rintro ⟨J,f,P,Q,g,w,h,a,b,c,d⟩
    exact ⟨J,f,P,Q,g,w,laws_iff.mpr h,a,b,c,d⟩

theorem tradeoff (he : 0 ≤ e) (hl : e ≤ Real.sqrt 2 - 1)
    (hw : 1/2 ≤ W) (hw' : W ≤ 1) (h0 : 0 ≤ U) (h1 : U ≤ 1) :
    scores e W U ↔ ∃ r, 0 ≤ r ∧ r ≤ e ∧
      W ≤ (1+d3 e r)/2 ∧ U ≤ e+r+Real.sqrt (e^2-r^2) := by
  exact scores_iff.trans (Light.joint_region he hl hw hw' h0 h1)

theorem rectangle (hl : Real.sqrt 2 - 1 ≤ e)
    (hw : 1/2 ≤ W) (hw' : W ≤ 1) (h0 : 0 ≤ U) (h1 : U ≤ 1) :
    scores e W U := by
  exact scores_iff.mpr (Light.joint_perfect hl hw hw' h0 h1)

theorem quarter_tradeoff :
    scores (1/4) (19/20) (3/5) ∧
    ∀ w u, scores (1/4) w u → 19/20 ≤ w → u ≤ 3/5 := by
  constructor
  · apply scores_iff.mpr
    refine ⟨Fin 3,inferInstance,Light.testP (3/5),Light.testQ (3/5),
      Light.decideZero,Light.declaring,?_,Light.forced_scores.1,
      (Light.careful_scores _).1,Light.forced_scores.2,(Light.careful_scores _).2⟩
    exact (laws_iff_finite (by norm_num)).mpr Light.possible_joint_sixty
  · intro w u h
    obtain ⟨J,_,P,Q,g,a,law,hg,ha,rfl,rfl⟩ := scores_iff.mp h
    exact conflict law false true g a hg ha

-- Lemma 7. Direct operator formulation, original weights, uniform over ALL contractions.
section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def entry (u : Basis B S → H) (A : H →L[ℂ] H) : Joint B S :=
  Matrix.of fun i j => inner ℂ (u i) (A (u j))

def normal (u : Basis B S → H) (A : H →L[ℂ] H) : Prop :=
  (∀ x y, inner ℂ (A x) y = inner ℂ x (A y)) ∧
  (∀ x, 0 ≤ inner ℂ x (A x)) ∧
  HasSum (fun i => (inner ℂ (u i) (A (u i))).re) 1

def capped (w : S → ℝ) (e : ℝ) (X : Joint B S) : Prop :=
  ∃ t, HasSum (fun p : S × B => w p.1 * (X (.inr p) (.inr p)).re) t ∧ t ≤ e

def embed (b : Finset B) (s : Finset S) : Basis b s ↪ Basis B S :=
  let i : b ↪ B := Function.Embedding.subtype _
  let j : s ↪ S := Function.Embedding.subtype _
  i.sumMap (j.prodMap i)

-- Test finite states using the compression of the original observable, with no postselection.
def closeTests (u : Basis B S → H) (A : H →L[ℂ] H)
    (b : Finset B) (s : Finset S) (X : Joint b s) (ε : ℝ) : Prop :=
  ∀ T : H →L[ℂ] H, ‖T‖ ≤ 1 →
    ∃ z : ℂ, HasSum (fun i => inner ℂ (u i) (A (T (u i)))) z ∧
      ‖z - (X * (entry u T).submatrix (embed b s) (embed b s)).trace‖ < ε

theorem approximation (u : Basis B S → H) (ho : Orthonormal ℂ u)
    (hp : ∀ x y : H, HasSum (fun i => inner ℂ x (u i) * inner ℂ (u i) y) (inner ℂ x y))
    (A C : H →L[ℂ] H) (ha : normal u A) (hc : normal u C)
    (hs : marginal (entry u A) = marginal (entry u C))
    (w : S → ℝ) (hg : ∀ s, 1 ≤ w s)
    (ca : capped w e (entry u A)) (cc : capped w e (entry u C)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ a : Finset B × Finset S in Filter.atTop,
      ∃ X Z : Joint a.1 a.2, finiteInputs (fun j => w j.val) e X Z ∧
        (twoLevels (marginal (entry u A)) → (reduced X).rank ≤ 2) ∧
        closeTests u A a.1 a.2 X ε ∧ closeTests u C a.1 a.2 Z ε := by
  classical
  let b : ONBasis (Basis B S) H := ⟨u,ho,hp⟩
  have h : Inputs b A C e w :=
    ⟨⟨⟨ha.1,ha.2.1⟩,ha.2.2⟩,⟨⟨hc.1,hc.2.1⟩,hc.2.2⟩,hs,hg,ca,cc⟩
  have test (D : H →L[ℂ] H) (hd : OpState b D) :
      ∀ᶠ a : Window B S in Filter.atTop,
        closeTests u D a.1 a.2 (approxState (coords b D) a) ε := by
    filter_upwards [hd.normal.receiver.positive_windows (S := S),
      hd.normal.err_limit.eventually (gt_mem_nhds he)] with a hz hl
    intro T ht
    refine ⟨pairing b D T,hd.trace_contract ht,?_⟩
    have eq := (hd.back_trace ht a).tsum_eq
    have lt := (hd.dual_estimate hz ht).trans_lt hl
    rw [show pairing b (D - back b D a) T = _ from eq] at lt
    exact lt
  filter_upwards [h.left.normal.receiver.positive_windows (S := S),
    test A h.left, test C h.right] with a hz xa xc
  have hadm := h.valid.admissible
    (show Effect (0 : Joint B S) from ⟨Matrix.PosSemidef.zero, by
      rw [sub_zero]; exact Matrix.PosSemidef.one⟩) hz
  exact ⟨_,_,⟨hadm.first,hadm.second,hadm.first_tr,hadm.second_tr,hadm.prior,
    retained_cost h.left.normal hg h.capA a,retained_cost h.right.normal hg h.capC a⟩,
    fun hr => approx_rank hr a,xa,xc⟩
end

end EnergyBit
end
