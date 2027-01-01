import Separation
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# IARN-004. Sharp asymptotics for finite readout alphabets
Working supplement for N D Birrell. Mathematical development and Lean
implementation with substantial AI assistance. See the proof guide.

The definitions in the first section refer to G in Separation.lean.
The final section proves the two limits, including a varying finite alphabet.
-/

/-! ## 01 · Defs -/

set_option autoImplicit false
noncomputable section
namespace Iarn4.Sharp
open Real Filter Topology
def ec := √2 - 1
def B := 4+2*√2
def delta (e : ℝ) := 1-(1+√2)*e
def J (h X Y : ℝ) :=
  ((1-h)*Y/(1-X)+(1+h)*X/(1-Y))/((1-h)*Y+(1+h)*X)
def C (h X Y : ℝ) :=
  (X*Y)^2/(128*B*(1+√(J h X Y))^2)
def Shape (h X Y : ℝ) := |h| < ec ∧ 0 < X ∧ X < 1 ∧ 0 < Y ∧ Y < 1
def values : Set ℝ := {z | ∃ h X Y, Shape h X Y ∧ z = C h X Y}
def Cstar := sSup values
def Cbin := (√2)^7*Cstar
def Ctri := ec/128
def Law (n p : ℕ) (c : ℝ) := Tendsto (fun e => G n e / delta e ^ p) (𝓝[<] ec) (𝓝 c)
end Iarn4.Sharp
end

/-! ## 02 · Basics -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Iarn4.Sharp
open Real Filter Topology

theorem sqrt2sq : (√2)^2 = (2:ℝ) := sq_sqrt (by norm_num)
theorem sqrt2lo : (1:ℝ) < √2 := by nlinarith only [sqrt2sq,sqrt_nonneg 2]
theorem ec_pos : 0 < ec := sub_pos.mpr sqrt2lo
theorem ec_lt : ec < 1/2 := by unfold ec; nlinarith only [sqrt2sq]
theorem B_pos : 0 < B := by unfold B; positivity
theorem delta_pos {e : ℝ} (h : e < ec) : 0 < delta e := by
  unfold delta; unfold ec at h
  nlinarith only [mul_lt_mul_of_pos_left h (show (0:ℝ)<1+√2 by positivity),sqrt2sq]

variable {h X Y : ℝ}
theorem J_pos (hh : |h| ≤ ec) (x0 : 0 < X) (x1 : X < 1) (y0 : 0 < Y) (y1 : Y < 1) :
    0 < J h X Y := by
  have h1 : 0 < 1-h := by linarith only [ec_lt,(abs_le.mp hh).2]
  have h2 : 0 < 1+h := by linarith only [ec_lt,(abs_le.mp hh).1]
  have hx := sub_pos.mpr x1
  have hy := sub_pos.mpr y1
  unfold J; positivity

theorem C_pos (hs : Shape h X Y) : 0 < C h X Y := by
  obtain ⟨_,hx,_,hy,_⟩ := hs
  have hb := B_pos
  unfold C; positivity

theorem values_bdd : BddAbove values := by
  refine ⟨1,?_⟩
  rintro z ⟨h,X,Y,⟨_,hx,hx',hy,hy'⟩,rfl⟩
  unfold C
  have hb : 1 ≤ B := by unfold B; linarith only [sqrt2lo]
  have hxy := mul_lt_mul_of_pos_left hy' hx
  have hxy' : (X*Y)^2 ≤ 1 := by nlinarith only [hxy,hx',mul_pos hx hy]
  rw [div_le_iff₀ (by have := B_pos; positivity)]
  have hJ := sqrt_nonneg (J h X Y)
  nlinarith only [hxy',hb,mul_nonneg (show 0 ≤ B by linarith only [hb])
    (show 0 ≤ (1+√(J h X Y))^2-1 by nlinarith only [hJ])]

theorem Cstar_pos : 0 < Cstar := by
  have h : Shape 0 (1/2) (1/2) := by
    unfold Shape; rw [abs_zero]; exact ⟨ec_pos,by norm_num⟩
  exact lt_of_lt_of_le (C_pos h) (le_csSup values_bdd ⟨_,_,_,h,rfl⟩)

theorem C_le (hh : |h| ≤ ec) (x0 : 0 < X) (x1 : X < 1) (y0 : 0 < Y) (y1 : Y < 1) :
    C h X Y ≤ Cstar := by
  have h1 : 0 < 1-h := by linarith only [ec_lt,(abs_le.mp hh).2]
  have h2 : 0 < 1+h := by linarith only [ec_lt,(abs_le.mp hh).1]
  have h3 : (1-h)*Y+(1+h)*X ≠ 0 := (add_pos (mul_pos h1 y0) (mul_pos h2 x0)).ne'
  have ht : Tendsto (fun t : ℝ => C ((1-t)*h) X Y) (𝓝[>] 0) (𝓝 (C h X Y)) := by
    have cont : ContinuousAt (fun t : ℝ => C ((1-t)*h) X Y) 0 := by
      unfold C J
      have := B_pos
      fun_prop (disch := first | positivity | simpa using h3 | exact (sub_pos.mpr x1).ne' |
        exact (sub_pos.mpr y1).ne')
    simpa using cont.continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
  apply le_of_tendsto ht
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  apply le_csSup values_bdd
  refine ⟨_,_,_,⟨?_,x0,x1,y0,y1⟩,rfl⟩
  rw [abs_mul,abs_of_pos (sub_pos.mpr ht')]
  nlinarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ht'.le),mul_pos ht ec_pos]

end Iarn4.Sharp
end

/-! ## 03 · Extract -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Iarn4.Extract
open ReadoutBounds Real Binary Filter Topology
def Caps (e limit : ℝ) : Prop := ∀ (R s A k h w g : ℝ) (L H : ReadoutBounds.Group k h),
  Point e R s A k h w → |h| *(1-R) ≤ R → 0 < g → L.M ≤ A → A ≤ H.M →
  L.Fits e R s g → H.Fits e R s g → g ≤ limit

def Finish (e limit : ℝ) : Prop := ∀ {Y : Type} [Fintype Y] {R T s g : ℝ},
  0 < e → e < 1/2 → 0 < R → |T| ≤ R → R ≤ e →
  0 < s → R^2+s^2 = e^2 → 0 < g → 0 < 1-e-R-s →
  ∀ (m d p D : Y → ℝ),
  (∀ i, m i ≤ 1 ∧ 0 < p i ∧ p i < 1 ∧ 0 < D i ∧ p i = m i^2-d i^2 ∧
    2*((1-R)*m i-T*d i) = (1-e-R-s)*(1+p i) ∧
    2*D i*p i = (1-p i)*(m i+|d i|)) →
  (∀ i j, ∃ X H Z : ℝ, |H| ≤ X ∧ X^2+Z^2 = e^2 ∧
    g*D i+(m i-1)*(X-R)+d i*(H-T)+s-Z ≤ 0 ∧
    g*D j+(m j-1)*(X-R)+d j*(H-T)+s-Z ≤ 0) →
  (¬ ∃ x y : ℝ, Inward R T x y ∧ ∀ i, (m i-(1-R/s))*x+d i*y < 0) →
  g ≤ limit

variable {e R T s g : ℝ}


/- The normalized contact value k lies strictly between zero and one.
   Take the smaller root of 2w = k(1+w²). -/
private theorem contactPoint
    (he : 0 < e) (he' : e < 1/2) (hR : 0 < R) (hT : |T| ≤ R) (hRe : R ≤ e)
    (hs : 0 < s) (hcircle : R^2+s^2 = e^2) (hgap : 0 < 1-e-R-s) :
    ∃ w, Point e R s (1-R/s) ((1-e-R-s)/(1-R)) (T/(1-R)) w := by
  let k := (1-e-R-s)/(1-R)
  have hR' : 0 < 1-R := by linarith only [he', hRe]
  have hk0 : 0 < k := div_pos hgap hR'
  have hk1 : k < 1 := (div_lt_one hR').mpr (by linarith only [he, hs])
  have hcontact : 1-e-R-s = k*(1-R) := (div_mul_cancel₀ _ hR'.ne').symm
  have hh : |T/(1-R)| ≤ 1-k := by
    rw [abs_div, abs_of_pos hR', div_le_iff₀ hR']
    linarith only [hT, hRe, hs, hcontact]
  let z := Real.sqrt (1-k^2)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz' : z^2 = 1-k^2 := Real.sq_sqrt (by nlinarith only [hk0, hk1])
  have hden : 0 < 1+z := by linarith only [hz]
  refine ⟨k/(1+z), he, hR.le, hs, hcircle, hcontact, ?_, hk0, hh, div_pos hk0 hden,
    (div_lt_one hden).mpr (by linarith only [hk1, hz]), ?_⟩
  · rw [sub_sub_cancel, div_mul_cancel₀ _ hs.ne']
  · change 2*(k/(1+z)) = k*(1+(k/(1+z))^2)
    field_simp
    nlinarith only [hz']

private def StrictInward (R T x y : ℝ) : Prop :=
  (T = R → y < x) ∧ (-T = R → -y < x)

/- The two faces cannot both be active at a positive radius. -/
private theorem strictMode (hR : 0 < R) (T : ℝ) :
    (∀ x y, StrictInward R T x y) ∨
    (∃ c f : ℝ, (c ≠ 0 ∨ f ≠ 0) ∧ (∀ x y, StrictInward R T x y → c*x+f*y < 0) ∧
      (∀ x y, c*x+f*y = -1 → StrictInward R T x y)) := by
  by_cases hp : T = R
  · have hn : -T ≠ R := by linarith only [hp, hR]
    refine Or.inr ⟨-1, 1, Or.inl (by norm_num), fun x y h => ?_, fun x y h => ?_⟩
    · linarith only [h.1 hp]
    · exact ⟨fun _ => by linarith only [h], fun heq => (hn heq).elim⟩
  by_cases hn : -T = R
  · refine Or.inr ⟨-1, -1, Or.inl (by norm_num), fun x y h => ?_, fun x y h => ?_⟩
    · linarith only [h.2 hn]
    · exact ⟨fun heq => (hp heq).elim, fun _ => by linarith only [h]⟩
  exact Or.inl fun _ _ => ⟨fun heq => (hp heq).elim, fun heq => (hn heq).elim⟩

/- The supporting tangent bounds the change in the circle ordinate.
   Spending at most half the strict margin gD permits a positive radial shift. -/
private theorem shiftCut {m d D X H Z δ : ℝ}
    (hR : 0 < R) (hs : 0 < s) (hcircle : R^2+s^2 = e^2) (hX : X^2+Z^2 = e^2)
    (hm : m ≤ 1) (hδ : 0 < δ) (hcost : 2*(R/s)*δ ≤ g*D)
    (h : g*D+(m-1)*(X-R)+d*(H-T)+s-Z ≤ 0) :
    (m-(1-R/s))*(X-R+δ)+d*(H-T) < 0 := by
  have ht : R/s*(X-R) ≤ s-Z := by
    apply le_of_mul_le_mul_right _ hs
    rw [mul_right_comm, div_mul_cancel₀ _ hs.ne']
    nlinarith only [hX, hcircle, sq_nonneg (X-R), sq_nonneg (Z-s)]
  linarith only [h, ht, hcost, mul_pos (div_pos hR hs) hδ,
    mul_le_mul_of_nonneg_right hm hδ.le]

theorem finish {limit : ℝ} (caps : Caps e limit) : Finish e limit := by
  intro Y _ R T s g he he' hR hT hRe hs hcircle hg hgap m d p D hc hpairs hnod
  let A := 1-R/s
  let k := (1-e-R-s)/(1-R)
  let h := T/(1-R)
  obtain ⟨w, hpoint⟩ := contactPoint he he' hR hT hRe hs hcircle hgap
  have hp : ∀ i j, ∃ x y, StrictInward R T x y ∧
      (m i-A)*x+d i*y < 0 ∧ (m j-A)*x+d j*y < 0 := by
    intro i j
    obtain ⟨X,H,Z,hH,hX,hi,hj⟩ := hpairs i j
    have hD (l : Y) : 0 < g*D l := mul_pos hg (hc l).2.2.2.1
    let δ := min (g*D i) (g*D j) / (2*(R/s))
    have hden : 0 < 2*(R/s) := by positivity
    have hδ : 0 < δ := div_pos (lt_min (hD i) (hD j)) hden
    have hmin : 2*(R/s)*δ = min (g*D i) (g*D j) := mul_div_cancel₀ _ hden.ne'
    refine ⟨X-R+δ, H-T, ?_, shiftCut hR hs hcircle hX (hc i).1 hδ ?_ hi,
      shiftCut hR hs hcircle hX (hc j).1 hδ ?_ hj⟩
    · exact ⟨fun hT' => by linarith only [hT', hδ, (abs_le.mp hH).2],
        fun hT' => by linarith only [hT', hδ, (abs_le.mp hH).1]⟩
    · exact hmin.le.trans (min_le_left _ _)
    · exact hmin.le.trans (min_le_right _ _)
  have hn : ¬ ∃ x y, StrictInward R T x y ∧ ∀ i, (m i-A)*x+d i*y < 0 := by
    rintro ⟨x, y, hxy, hall⟩
    exact hnod ⟨x, y, ⟨fun ht => (hxy.1 ht).le, fun ht => (hxy.2 ht).le⟩, hall⟩
  obtain ⟨⟨i,j,a,ha,ha',had,hal⟩, ⟨u,v,b,hb,hb',hbd,hbh⟩⟩ :=
    bracket (fun i => m i-A) d (StrictInward R T) hp hn (strictMode hR T)
  let C : Y → Cut k h := fun l =>
    ⟨m l, d l, p l, D l, (hc l).1, (hc l).2.1, (hc l).2.2.1, (hc l).2.2.2.1.le,
      (hc l).2.2.2.2.1, by
        have hR' : 0 < 1-R := by linarith only [hRe, he']
        unfold h k
        field_simp
        linarith only [(hc l).2.2.2.2.2.1], (hc l).2.2.2.2.2.2⟩
  let G (i j : Y) (t : ℝ) (ht : 0 < t) (ht' : t < 1)
      (hd : t*d i+(1-t)*d j = 0) : ReadoutBounds.Group k h :=
    ⟨C i, C j, t, ht, ht', hd⟩
  have fits (i j : Y) (t : ℝ) (ht : 0 < t) (ht' : t < 1)
      (hd : t*d i+(1-t)*d j = 0) : (G i j t ht ht' hd).Fits e R s g := by
    obtain ⟨X,H,Z,_,hX,hi,hj⟩ := hpairs i j
    refine ⟨X,Z,hX,?_⟩
    change g*(t*D i+(1-t)*D j)+(t*m i+(1-t)*m j-1)*(X-R)+s-Z ≤ 0
    have hd' : (t*d i+(1-t)*d j)*(H-T) = 0 := by rw [hd, zero_mul]
    linarith only [hd', mul_nonpos_of_nonneg_of_nonpos ht.le hi,
      mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ht').le hj]
  have hlo : (G i j a ha ha' had).M ≤ A := by
    change a*m i+(1-a)*m j ≤ A
    linarith only [hal]
  have hhi : A ≤ (G u v b hb hb' hbd).M := by
    change A ≤ b*m u+(1-b)*m v
    linarith only [hbh]

  refine caps R s A k h w g _ _ hpoint ?_ hg hlo hhi (fits i j a ha ha' had) (fits u v b hb hb' hbd)
  have hn : 0 < 1-R := by linarith only [hRe,he']
  unfold h
  rw [abs_div,abs_of_pos hn,div_mul_cancel₀ _ hn.ne']
  exact hT

variable {τ : ℝ}
def Least {Y : Type} (τ e r t g : ℝ) (p q : Y → ℝ) :=
  Feas e r t g p q ∧ (∀ R T G, Feas e R T G p q → τ ≤ G → g ≤ G)



variable {Y : Type} {r t : ℝ} {p q : Y → ℝ}

private def budgetBox (τ e : ℝ) (p q : Y → ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc (0,-e,τ) (e,e,2) ∩
    {z | |z.2.1| ≤ z.1 ∧ ∀ i, Cuts e z.1 z.2.1 z.2.2 (p i) (q i)}

private theorem compactBox : IsCompact (budgetBox τ e p q) := by
  apply isCompact_Icc.inter_right
  rw [Set.ofPred_and]
  refine (isClosed_le (by fun_prop) (by fun_prop)).inter ?_
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  unfold Cuts
  repeat' (rw [Set.ofPred_forall]; apply isClosed_iInter; intro)
  unfold F S rhs A B
  exact isClosed_le (by fun_prop) (by fun_prop)

private theorem inBox (hf : Feas e r t g p q) (hl : τ ≤ g) (hu : g ≤ 2) :
    (r,t,g) ∈ budgetBox τ e p q := by
  have hT := abs_le.mp (hf.1.left.trans hf.1.right)
  exact ⟨⟨⟨hf.1.r0, hT.1, hl⟩, hf.1.right, hT.2, hu⟩, hf.1.left, hf.2.2⟩

theorem opt (ht : 0 < τ) (ht' : τ ≤ 1) (he : 0 < e) (hc : e < 1/2) (l : ∀ i, Law (p i) (q i)) :
    ∃ r t g, Least τ e r t g p q := by
  have hz : Zone e 0 0 := ⟨he, hc, by simp, he.le⟩
  have hstart : Feas e 0 0 1 p q := by
    refine ⟨hz, zero_lt_one, fun i => ?_⟩
    have hi := l i
    have law : Law (1-q i) (q i) :=
      ⟨by linarith only [hi.pv, hi.top], hi.qv, by linarith⟩
    apply move_cut (above hz law (by unfold A B; linarith))
    exact ⟨by linarith only [hi.top], le_rfl, by linarith only [hi.pv, hi.qv], law.top⟩
  have hne : (budgetBox τ e p q).Nonempty :=
    ⟨_, inBox hstart ht' (by norm_num)⟩
  have hcont : Continuous (fun z : ℝ × ℝ × ℝ => z.2.2) := by fun_prop
  obtain ⟨⟨r,t,g⟩, hm, hmin⟩ := compactBox.exists_isMinOn hne hcont.continuousOn
  have hlow : τ ≤ g := hm.1.1.2.2
  have hhigh : g ≤ 2 := hm.1.2.2.2
  refine ⟨r,t,g, ⟨⟨he, hc, hm.2.1, hm.1.2.1⟩, by linarith only [hlow,ht], hm.2.2⟩, ?_⟩
  intro R T G hf hl
  rcases le_total G 2 with hu | hu
  · exact hmin (inBox hf hl hu)
  · exact hhigh.trans hu

/- A single small step works for all rows by finiteness. Taking the largest
   of their improved budgets and the floor still gives a strict improvement. -/
theorem nolower (ht : 0 < τ) {Y : Type} [Fintype Y] {e r t g x y : ℝ} {p q : Y → ℝ}
    (h : Least τ e r t g p q) (hg : τ < g)
    (hz : ∀ᶠ a : ℝ in 𝓝[>] 0, Zone e (r+a*x) (t+a*y))
    (hl : ∀ i, LowerAt e r t g (p i) (q i) x y) : False := by
  classical
  have hrows : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i, ∃ G : ℝ, G < g ∧
      Cuts e (r+a*x) (t+a*y) G (p i) (q i) :=
    eventually_all.mpr fun i => hz.mp (hl i)
  obtain ⟨a, ha, hstep⟩ := (hz.and hrows).exists
  choose f hf hcuts using hstep
  let budgets := insert (τ : ℝ) (Finset.univ.image f)
  have hbase : (τ : ℝ) ∈ budgets := Finset.mem_insert_self _ _
  obtain ⟨G, hG, hmax⟩ := budgets.exists_max_image id ⟨_, hbase⟩
  have hlo : τ ≤ G := hmax _ hbase
  have hlt : G < g := by
    rcases Finset.mem_insert.mp hG with rfl | hmem
    · exact hg
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
    exact hf i
  apply (not_le.mpr hlt)
  apply h.2 _ _ G ⟨ha, by linarith only [hlo,ht], ?_⟩ hlo
  intro i u v hu hv huv
  have hi : f i ≤ G := hmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f
    (Finset.mem_univ i)))
  exact (hcuts i u v hu hv huv).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hi (Wpos hv huv).le) _)


theorem nonemptyMin (ht : 0 < τ) {Y : Type} [Fintype Y] {p q : Y → ℝ}
    (h : Least τ e r t g p q) (hg : τ < g)
    (l : ∀ i, Law (p i) (q i)) : ∃ i, ¬ Stable e r t g (p i) (q i) := by
  by_contra! h'
  exact nolower ht h hg (zone_step (x:=0) (y:=0) h.1.1 ⟨fun _ => le_rfl,fun _ => by simp⟩
    (fun _ => le_rfl)) fun i => stable_lower (l i) h.1.2.1 (h' i)


def Repair (e limit : ℝ) : Prop := ∀ {Y : Type} [Fintype Y], 0 < e →
  e < Real.sqrt 2 - 1 → ∀ p q : Y → ℝ,
  (∀ i, 0 ≤ p i ∧ 0 ≤ q i ∧ p i + q i ≤ 1) →
  (∀ i j, ∃ r t : ℝ, |t| ≤ r ∧ r ≤ e ∧ Bin e r t (p i) (q i) ∧ Bin e r t (p j) (q j)) →
  ∃ (r t g : ℝ) (U V : Y → ℝ), |t| ≤ r ∧ r ≤ e ∧ g ≤ limit ∧
    ∀ i, Bin e r t (U i) (V i) ∧ p i ≤ U i ∧ q i ≤ V i ∧ U i-p i+(V i-q i) ≤ g

variable [Fintype Y]
theorem minval {limit : ℝ} (ht : 0 < τ) (caps : Caps e limit) (l : ∀ i, Law (p i) (q i))
    (pairs : ∀ i j, ∃ R T : ℝ, |T| ≤ R ∧ R ≤ e ∧
      Bin e R T (p i) (q i) ∧ Bin e R T (p j) (q j))
    (h : Least τ e r t g p q) (hg : τ < g) : g ≤ limit := by
  classical
  have z := h.1.1
  have hpos := h.1.2.1
  let I := {i : Y // ¬ Stable e r t g (p i) (q i)}
  let c : ∀ i : I, Act e r t g (p i.val) (q i.val) :=
    fun i => Classical.choice ((contact_or_good z (l i.val) hpos
      (h.1.2.2 i.val)).resolve_left i.property)
  have no_dir (x y : ℝ) (hin : Inward r t x y) (hx : r=e → x ≤ 0)
      (hd : ∀ i : I, Dir e r t x y (c i).u (c i).v) : False := by
    apply nolower ht h hg (zone_step z hin hx)
    intro k
    by_cases hk : Stable e r t g (p k) (q k)
    · exact stable_lower (l k) hpos hk
    · exact active_lower (l k) hpos (c ⟨k,hk⟩) (hd ⟨k,hk⟩)
  have hr : 0 < r := by
    rcases z.r0.eq_or_lt with f|f
    · exact (no_dir 1 0 ⟨fun _ => by norm_num,fun _ => by norm_num⟩
        (fun heq => by linarith only [heq,f,z.lo])
        (fun k => at_origin z f.symm (c k))).elim
    exact f
  have hs : 0 < S e r := by
    rcases (show 0 ≤ S e r from sqrt_nonneg _).eq_or_lt with f|f
    · have hin : Inward r t (-1) (-(t/r)) := by
        constructor
        · intro ht; rw [ht,div_self hr.ne']
        · intro ht; rw [show t = -r by linarith only [ht],neg_div,div_self hr.ne']; norm_num
      exact (no_dir (-1) (-(t/r)) hin (fun _ => by norm_num)
        (fun k => upper_end z f.symm _ _ _)).elim
    exact f
  obtain ⟨i,hi⟩ := nonemptyMin ht h hg l
  have hf := (c ⟨i,hi⟩).fpos
  refine finish caps (Y:=I) z.lo z.hi hr z.left z.right hs z.circle hpos hf
    (fun k => M (c k).u (c k).v) (fun k => D (c k).u (c k).v)
    (fun k => (c k).u*(c k).v) (fun k => W (c k).u (c k).v/2) ?_ ?_ ?_
  · intro k
    have a := (c k).up
    have b := (c k).vp
    have u := (c k).prod
    exact ⟨((c k).small z).le,mul_pos a b,u,half_pos (Wpos b u),
      by unfold M D; ring,(c k).touch_line,osc a b u⟩
  · intro j k
    obtain ⟨R,T,hT,hR,hj,hk⟩ := pairs j.val k.val
    have z' : Zone e R T := ⟨z.lo,z.hi,hT,hR⟩
    exact ⟨R,T,S e R,hT,z'.circle,(c j).step hj,(c k).step hk⟩
  · rintro ⟨x,y,hin,hxy⟩
    exact no_dir x y hin (fun f => by
      have circ := z.circle
      rw [f] at circ hs
      linarith only [circ,sq_pos_of_pos hs])
      (fun k => dir_of_slope hs (hxy k))

theorem repair {limit : ℝ} (ht : 0 < limit) (caps : Caps e limit) : Repair e limit := by
  let τ := min limit 1
  have hτ : 0 < τ := lt_min ht zero_lt_one
  intro Y _ he hc p q law pairs
  have l : ∀ i, Law (p i) (q i) := fun i => ⟨(law i).1,(law i).2.1,(law i).2.2⟩
  have hc' : e < 1/2 := by
    nlinarith only [hc,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  obtain ⟨r,t,g,h⟩ := opt hτ (min_le_right _ _) he hc' l
  have small : g ≤ limit := by
    rcases le_or_gt g τ with hg|hg
    · exact hg.trans (min_le_left _ _)
    exact minval hτ caps l pairs h hg
  have z := h.1.1
  have repaired (i : Y) : ∃ U V, Bin e r t U V ∧ Move (p i) (q i) g U V := by
    rcases contact_or_good z (l i) h.1.2.1 (h.1.2.2 i) with ⟨U,V,m,f⟩ | hc
    · exact ⟨U,V,f.bin z (m.law (l i)),m⟩
    · let c := Classical.choice hc
      exact ⟨c.U,c.V,c.fitting z (l i),c.mv⟩
  choose U V hfit hmove using repaired
  exact ⟨r,t,g,U,V,z.left,z.right,small,
    fun i => ⟨hfit i,(hmove i).l,(hmove i).r,(hmove i).cost⟩⟩


end Iarn4.Extract
namespace Iarn4.Extract

namespace Scores

variable {Y J : Type} [Fintype J] {e r t : ℝ}

private theorem pair_fit {P Q : Y → J → ℝ} (h : Two e P Q) (i j : Y) :
    ∃ r t, |t| ≤ r ∧ r ≤ e ∧ Fit e r t (P i) (Q i) ∧ Fit e r t (P j) (Q j) := by
  obtain ⟨r,t,ht,hr,hf⟩ := necessary_all (h i j)
  exact ⟨r,t,ht,hr,hf true,hf false⟩

private theorem laws {P Q : Y → J → ℝ} (h : Two e P Q) (i : Y) :
    (∀ j, 0 ≤ P i j) ∧ (∀ j, 0 ≤ Q i j) ∧ (∑ j, P i j) = 1 ∧ (∑ j, Q i j) = 1 := by
  obtain ⟨_,_,_,_,⟨hp,hq,hp1,hq1,_⟩,_⟩ := pair_fit h i i
  exact ⟨hp,hq,hp1,hq1⟩

private theorem reindex (σ : Equiv.Perm J) {P Q : J → ℝ} (h : Fit e r t P Q) :
    Fit e r t (fun j => P (σ j)) (fun j => Q (σ j)) := by
  obtain ⟨hp,hq,hp1,hq1,f,g,hf,hg,mf,mg,ha⟩ := h
  exact ⟨fun j => hp (σ j),fun j => hq (σ j),(Equiv.sum_comp σ P).trans hp1,
    (Equiv.sum_comp σ Q).trans hq1,fun j => f (σ j),fun j => g (σ j),
    fun j => hf (σ j),fun j => hg (σ j),
    (Equiv.sum_comp σ f).trans mf,(Equiv.sum_comp σ g).trans mg,
    ha.trans_eq (Equiv.sum_comp σ (fun j => Real.sqrt (f j*g j))).symm⟩

/-- The outcome more likely under the first preparation is labelled zero. -/
private theorem orient (P Q : Fin 2 → ℝ)
    (h : (∀ j, 0 ≤ P j) ∧ (∀ j, 0 ≤ Q j) ∧ (∑ j, P j) = 1 ∧ (∑ j, Q j) = 1) :
    ∃ (σ : Equiv.Perm (Fin 2)) (p q : ℝ), 0 ≤ p ∧ 0 ≤ q ∧ p+q ≤ 1 ∧
      (fun j => P (σ j)) = ![1-p,p] ∧ (fun j => Q (σ j)) = ![q,1-q] := by
  obtain ⟨hp,hq,hp1,hq1⟩ := h
  rw [Fin.sum_univ_two] at hp1 hq1
  by_cases hle : P 1 + Q 0 ≤ 1
  · refine ⟨Equiv.refl _,P 1,Q 0,hp 1,hq 0,hle,?_,?_⟩
    · funext j
      fin_cases j
      · change P 0 = 1-P 1
        linarith only [hp1]
      · rfl
    · funext j
      fin_cases j
      · rfl
      · change Q 1 = 1-Q 0
        linarith only [hq1]
  · refine ⟨Equiv.swap 0 1,P 0,Q 1,hp 0,hq 1,by linarith only [hp1,hq1,hle],?_,?_⟩
    · funext j
      fin_cases j
      · change P (Equiv.swap 0 1 0) = 1-P 0
        rw [Equiv.swap_apply_left]
        linarith only [hp1]
      · change P (Equiv.swap 0 1 1) = P 0
        rw [Equiv.swap_apply_right]
    · funext j
      fin_cases j
      · change Q (Equiv.swap 0 1 0) = Q 1
        rw [Equiv.swap_apply_left]
      · change Q (Equiv.swap 0 1 1) = 1-Q 1
        rw [Equiv.swap_apply_right]
        linarith only [hq1]

private def score (S T P Q : Fin 2 → ℝ) :=
  (∑ j, (S j * P j + T j * Q j))/2

private theorem score_perm (σ : Equiv.Perm (Fin 2)) (S T P Q : Fin 2 → ℝ) :
    score S T P Q = score (fun j => S (σ j)) (fun j => T (σ j))
      (fun j => P (σ j)) (fun j => Q (σ j)) :=
  congrArg (fun x : ℝ => x/2) (Equiv.sum_comp σ (fun j => S j * P j + T j * Q j)).symm

/-- Each change in error moves the same mass between two bins. The
payoff difference across the bins is bounded by two. -/
private theorem score_loss {p q u v : ℝ} {S T : Fin 2 → ℝ}
    (hs : ∀ j, |S j| ≤ 1) (ht : ∀ j, |T j| ≤ 1) (hp : p ≤ u) (hq : q ≤ v) :
    score S T ![1-p,p] ![q,1-q] - score S T ![1-u,u] ![v,1-v] ≤ u-p+(v-q) := by
  have hS : S 0 - S 1 ≤ 2 := by
    linarith only [(abs_le.mp (hs 0)).2,(abs_le.mp (hs 1)).1]
  have hT : T 1 - T 0 ≤ 2 := by
    linarith only [(abs_le.mp (ht 1)).2,(abs_le.mp (ht 0)).1]
  simp only [score,Fin.sum_univ_two]
  change (S 0*(1-p) + T 0*q + (S 1*p + T 1*(1-q)))/2 -
    (S 0*(1-u) + T 0*v + (S 1*u + T 1*(1-v)))/2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hS (sub_nonneg.mpr hp),
    mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hq)]

variable [Fintype Y] {P Q : Y → Fin 2 → ℝ}

theorem interior {limit : ℝ} (core : Repair e limit) (he : 0 < e) (hc : e < Real.sqrt 2 - 1)
    (h : Two e P Q) :
    ∃ U V, Physical e U V ∧
      ∀ w S T, Valid w S T → Pay w S T P Q - Pay w S T U V ≤ limit := by
  classical
  choose σ p q hp hq hsum hP hQ using fun i => orient (P i) (Q i) (laws h i)
  have bin {r t : ℝ} (i : Y) (hf : Fit e r t (P i) (Q i)) : Bin e r t (p i) (q i) := by
    have h' := reindex (σ i) hf
    rw [hP i,hQ i] at h'
    exact h'
  have pairs (i j : Y) :
      ∃ r t, |t| ≤ r ∧ r ≤ e ∧ Bin e r t (p i) (q i) ∧ Bin e r t (p j) (q j) := by
    obtain ⟨r,t,ht,hr,hi,hj⟩ := pair_fit h i j
    exact ⟨r,t,ht,hr,bin i hi,bin j hj⟩
  obtain ⟨r,t,g,u,v,ht,hr,hg,hout⟩ :=
    core he hc p q (fun i => ⟨hp i,hq i,hsum i⟩) pairs
  let U (i : Y) (j : Fin 2) := ![1-u i,u i] ((σ i).symm j)
  let V (i : Y) (j : Fin 2) := ![v i,1-v i] ((σ i).symm j)
  have out : Common e U V :=
    ⟨r,t,ht,hr,fun i => reindex (σ i).symm (hout i).1⟩
  refine ⟨U,V,sufficient he.le hc.le out,?_⟩
  rintro w S T ⟨hw,hw1,hs,hT⟩
  have row (i : Y) : score (S i) (T i) (P i) (Q i) - score (S i) (T i) (U i) (V i) ≤ g := by
    have hU : (fun j => U i (σ i j)) = ![1-u i,u i] := by
      funext j
      simp only [U,Equiv.symm_apply_apply]
    have hV : (fun j => V i (σ i j)) = ![v i,1-v i] := by
      funext j
      simp only [V,Equiv.symm_apply_apply]
    rw [score_perm (σ i) _ _ (P i) (Q i),score_perm (σ i) _ _ (U i) (V i),hP i,hQ i,hU,hV]
    obtain ⟨_,hu,hv,hb⟩ := hout i
    exact (score_loss (fun j => hs i (σ i j)) (fun j => hT i (σ i j)) hu hv).trans hb
  unfold Pay
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, w i * g := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (row i) (hw i)
    _ = g := by rw [← Finset.sum_mul,hw1,one_mul]
    _ ≤ limit := hg


end Scores

theorem bound {e limit : ℝ} (ht : 0 < limit) (he : 0 < e) (hc : e < Real.sqrt 2 - 1)
    (caps : Caps e limit) : G 2 e ≤ limit := by
  unfold G
  rcases (Achievable e 2).eq_empty_or_nonempty with hz|hne
  · rw [hz,Real.sSup_empty]; exact ht.le
  apply csSup_le hne
  rintro v ⟨I,f,P,Q,h,w,S,T,valid,low⟩
  obtain ⟨U,V,hp,hh⟩ := Scores.interior (repair ht caps) he hc h
  exact (low _ _ hp).trans (hh w S T valid)

end Iarn4.Extract
end

/-! ## 04 · UpBase -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Iarn4.Sharp
open ReadoutBounds Real Filter Topology

variable {e R s A k h w g c : ℝ}

/-- Squaring the circle support inequality retains the limiting curvature. -/
theorem sharp_regret {M D : ℝ} (P : Point e R s A k h w)
    (hg : 0 < g) (hd : 0 ≤ D) (hm : M ≤ w)
    (hf : ∃ x y : ℝ, x^2+y^2=e^2 ∧ g*D+(M-1)*(x-R)+s-y ≤ 0) :
    2*(s+(1-w)*R)*g*D ≤ s^2*(M-A)^2 := by
  obtain ⟨x,y,hxy,hf⟩ := hf
  have hz : 0 ≤ g*D := mul_nonneg hg.le hd
  have hr : 0 ≤ (1-M)*R :=
    mul_nonneg (sub_nonneg.mpr ((hm).trans P.w1.le)) P.R0
  have ht : s+(1-M)*R+g*D ≤ y+(1-M)*x := by linarith only [hf]
  have hsq := pow_le_pow_left₀ (add_nonneg (add_nonneg P.s0.le hr) hz) ht 2
  have hc : (s+(1-M)*R+g*D)^2 ≤
      (1+(1-M)^2)*(R^2+s^2) := by
    apply hsq.trans
    rw [P.circle, ← hxy]
    linarith only [sq_nonneg (x-(1-M)*y)]
  have hgrad : R-(1-M)*s = s*(M-A) := by linarith only [P.grad]
  have hdiff : (R-(1-M)*s)^2 = s^2*(M-A)^2 := by rw [hgrad, mul_pow]
  linarith only [hdiff, hc, sq_nonneg (g*D),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (hm)) P.R0) hz]

namespace Up

structure Bad (c : ℝ) where
  e : ℝ
  R : ℝ
  s : ℝ
  A : ℝ
  k : ℝ
  h : ℝ
  w : ℝ
  g : ℝ
  L : ReadoutBounds.Group k h
  H : ReadoutBounds.Group k h
  P : Point e R s A k h w
  hh : |h| *(1-R) ≤ R
  hg : 0 < g
  lo : L.M ≤ A
  hi : A ≤ H.M
  fl : L.Fits e R s g
  fh : H.Fits e R s g
  dl : 0 ≤ L.l.d
  dr : L.r.d ≤ 0
  bad : c * delta e ^ 7 < g

theorem orient (L H : ReadoutBounds.Group k h) (P : Point e R s A k h w)
    (hh : |h| *(1-R) ≤ R) (hg : 0 < g) (lo : L.M ≤ A) (hi : A ≤ H.M)
    (fl : L.Fits e R s g) (fh : H.Fits e R s g) (bad : c * delta e ^ 7 < g) :
    ∃ z : Bad c, z.e = e := by
  rcases le_total 0 L.l.d with hl | hl
  · have hr : L.r.d ≤ 0 := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr L.t1)
      linarith only [L.neutral, mul_nonneg L.t0.le hl]
    exact ⟨⟨e,R,s,A,k,h,w,g,L,H,P,hh,hg,lo,hi,fl,fh,hl,hr,bad⟩, rfl⟩
  have hr : 0 ≤ L.r.d := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr L.t1)
    linarith only [L.neutral, mul_nonpos_of_nonneg_of_nonpos L.t0.le hl]
  let G : ReadoutBounds.Group k h :=
    ⟨L.r,L.l,1-L.t,sub_pos.mpr L.t1,by linarith only [L.t0],by linarith only [L.neutral]⟩
  have hm : G.M = L.M := by unfold G ReadoutBounds.Group.M; dsimp; ring
  have hd : G.cost = L.cost := by unfold G ReadoutBounds.Group.cost; dsimp; ring
  have fg : G.Fits e R s g := by unfold ReadoutBounds.Group.Fits; rw [hm, hd]; exact fl
  exact ⟨⟨e,R,s,A,k,h,w,g,G,H,P,hh,hg,hm.le.trans lo,hi,fg,fh,hr,hl,bad⟩, rfl⟩

def u (b : Cut k h) := 2*|b.d|/k
def den (p h a : ℝ) := 1+p-(1-h)*a
def num (p h a : ℝ) := (1+p+h*a)^2-a^2

theorem cut_id (b : Cut k h) (hk : 0 < k) {H : ℝ} (hh : h*b.d = H*|b.d|) :
    0 < den b.p H (u b) ∧
    k*b.D*den b.p H (u b) = 1-b.p ∧
    4*b.p = k^2 * num b.p H (u b) := by
  have ht : 2*b.m = k*(1+b.p+H*u b) := by
    unfold u
    field_simp
    linarith only [b.touch,hh]
  have ht' : k*u b = 2*|b.d| := mul_div_cancel₀ _ hk.ne'
  have hden : k * den b.p H (u b) = 2*(b.m-|b.d|) := by
    unfold den
    linarith only [ht,ht']
  have hD : k*b.D*den b.p H (u b) = 1-b.p := by
    apply mul_right_cancel₀ b.p0.ne'
    have he : (b.m+|b.d|)*(b.m-|b.d|) = b.p := by
      linarith only [sq_abs b.d,b.prod]
    linear_combination b.D*b.p*hden + (b.m-|b.d|)*b.osc + (1-b.p)*he
  have hpos : 0 < den b.p H (u b) := by
    by_contra! hn
    linarith only [hD,b.p1,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk.le b.D0) hn]
  refine ⟨hpos,hD,?_⟩
  unfold num
  linarith only [congrArg (fun x : ℝ => x^2) ht, congrArg (fun x : ℝ => x^2) ht',
    b.prod, sq_abs b.d]

namespace Bad
variable (z : Bad c)

def a := u z.L.l
def b := u z.L.r
def D := z.k*z.L.cost
def Q := (z.w-z.L.M)/z.k^3
def X := (1-z.h)*z.a
def Y := (1+z.h)*z.b

theorem neu : z.L.t*z.a = (1-z.L.t)*z.b := by
  unfold a b u
  rw [abs_of_nonneg z.dl, abs_of_nonpos z.dr]
  have hk := z.P.k0
  field_simp
  linarith only [z.L.neutral]

theorem plus :
    0 < den z.L.l.p z.h z.a ∧
    z.k*z.L.l.D*den z.L.l.p z.h z.a = 1-z.L.l.p ∧
    4*z.L.l.p = z.k^2 * num z.L.l.p z.h z.a :=
  cut_id _ z.P.k0 (by rw [abs_of_nonneg z.dl])

theorem minus :
    0 < den z.L.r.p (-z.h) z.b ∧
    z.k*z.L.r.D*den z.L.r.p (-z.h) z.b = 1-z.L.r.p ∧
    4*z.L.r.p = z.k^2 * num z.L.r.p (-z.h) z.b :=
  cut_id _ z.P.k0 (by rw [abs_of_nonpos z.dr, neg_mul_neg])

theorem width :
    z.Q = ((1+z.w^2)^2-z.L.t*num z.L.l.p z.h z.a-
      (1-z.L.t)*num z.L.r.p (-z.h) z.b)/8 := by
  have hk := z.P.k0
  have hm := z.L.mean
  unfold ReadoutBounds.Group.P at hm
  unfold Q
  field_simp
  linear_combination 4*z.P.base - 4*hm - z.k*z.L.t*z.plus.2.2 -
    z.k*(1-z.L.t)*z.minus.2.2 + z.k*(2*z.w+z.k*(1+z.w^2))*z.P.base

end Bad
end Up
end Iarn4.Sharp


namespace Iarn4.Sharp
open ReadoutBounds Real Filter Topology

theorem point_limit {α : Type} {l : Filter α} {e R s A k h w : α → ℝ}
    (he : Tendsto e l (𝓝[<] ec))
    (P : ∀ z, Point (e z) (R z) (s z) (A z) (k z) (h z) (w z))
    (ha : ∀ z, 0 ≤ A z) (hb : ∀ z, A z ≤ w z) :
    Tendsto R l (𝓝 ((1-ec)/2)) ∧ Tendsto s l (𝓝 ((1-ec)/2)) ∧
    Tendsto k l (𝓝 0) ∧ Tendsto w l (𝓝 0) ∧
    Tendsto (fun z => delta (e z)/k z) l (𝓝 (√2/2)) ∧
    Tendsto (fun z => w z/delta (e z)) l (𝓝 (√2/2)) := by
  have sq2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have ht : delta ec = 0 := by unfold delta ec; linarith only [sq2]
  have he' : Tendsto e l (𝓝 ec) := he.mono_right nhdsWithin_le_nhds
  have hd : Tendsto (fun z => delta (e z)) l (𝓝 0) := by
    conv_rhs => rw [← ht]
    unfold delta
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul he')
  have hev : ∀ᶠ z in l, e z < ec := he.eventually (eventually_mem_nhdsWithin)
  have hpos : ∀ᶠ z in l, 0 < delta (e z) := by
    filter_upwards [hev] with z hz
    unfold delta at *
    linarith only [ht,mul_pos (show 0 < 1+√2 by positivity) (sub_pos.mpr hz)]
  have hwk (z) : w z ≤ k z := by
    have C := P z
    nlinarith only [C.base, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ C.w0.le C.w1.le 2) C.k0.le]
  have hk : Tendsto k l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun z => 2*delta (e z)) l (𝓝 0) by
        simpa using (tendsto_const_nhds (x := (2:ℝ))).mul hd)
    · exact Eventually.of_forall fun z => (P z).k0.le
    · exact hpos.mono fun z hz => circle_deficit (P z) (ha z) (hb z) hz.le
  have hw := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hk
    (fun z => (P z).w0.le) hwk
  have hse (z) : s z ≤ e z := by
    nlinarith only [(P z).circle,(P z).e0,sq_nonneg (R z)]
  have hsr : Tendsto (fun z => s z-R z) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun z => w z*e z) l (𝓝 0) by simpa using hw.mul he')
    · intro z
      linarith only [(P z).grad,mul_nonneg (ha z) (P z).s0.le]
    · intro z
      linarith only [(P z).grad,mul_le_mul (hb z) (hse z) (P z).s0.le (P z).w0.le]
  have hsum : Tendsto (fun z => 1-e z-R z-s z) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk
    · filter_upwards [hev] with z hz
      have hr : R z ≤ s z := by
        linarith only [(P z).grad,mul_nonneg (ha z) (P z).s0.le]
      rw [(P z).contact]
      apply mul_nonneg (P z).k0.le
      unfold ec at hz
      nlinarith only [hz, hse z, hr, sq2]
    · exact Eventually.of_forall fun z => by
        linarith only [(P z).contact,mul_nonneg (P z).k0.le (P z).R0]
  have hr : Tendsto R l (𝓝 ((1-ec)/2)) := by
    have hlim := (((tendsto_const_nhds (x := (1:ℝ))).sub he').sub hsum).sub hsr
    convert hlim.div_const 2 using 1
    · ext z
      ring
    · ring_nf
  have hs : Tendsto s l (𝓝 ((1-ec)/2)) := by
    convert hsr.add hr using 1
    · ext z
      ring
    · ring_nf
  have hratio : Tendsto (fun z => delta (e z)/k z) l (𝓝 (√2/2)) := by
    have hn : Tendsto (fun z => 1-R z) l (𝓝 (√2/2)) := by
      convert (tendsto_const_nhds (x := (1:ℝ))).sub hr using 2
      unfold ec
      ring
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun z => 1-R z-k z) l (𝓝 (√2/2)) by simpa using hn.sub hk) hn
    · filter_upwards [hev] with z hz
      have C := P z
      have h1 : s z ≤ 1 := by unfold ec at hz; nlinarith only [hse z, hz, sq2]
      have h2 : (R z-s z)^2 ≤ s z*(k z)^2 := by
        rw [show R z-s z = -A z*s z by linarith only [C.grad], mul_pow, neg_sq]
        have h3 := pow_le_pow_left₀ (ha z) ((hb z).trans (hwk z)) 2
        rw [mul_comm (A z^2)]
        exact mul_le_mul (by nlinarith only [C.s0,h1]) h3 (sq_nonneg _) C.s0.le
      have h3 : √2*e z-R z-s z ≤ k z^2 := by
        have hs2 : 0 ≤ √2*e z+R z := add_nonneg (by have := C.e0; positivity) C.R0
        apply le_of_mul_le_mul_right _ (add_pos_of_nonneg_of_pos hs2 C.s0)
        linarith only [C.circle,h2, mul_nonneg hs2 (sq_nonneg (k z)),
          congrArg (fun x : ℝ => x*e z^2) sq2]
      rw [le_div_iff₀ C.k0]
      unfold delta
      linarith only [C.contact,h3]
    · exact Eventually.of_forall fun z => by
        have C := P z
        have h3 : R z+s z ≤ √2*e z := by
          have hs2 : 0 < √2*e z := by have := C.e0; positivity
          nlinarith only [hs2,C.circle,sq_nonneg (R z-s z),congrArg (fun x : ℝ => x*e z^2) sq2]
        rw [div_le_iff₀ C.k0]
        unfold delta
        linarith only [C.contact,h3]
  refine ⟨hr,hs,hk,hw,hratio,?_⟩
  have hl : Tendsto (fun z => (1+w z^2)/2) l (𝓝 (1/2)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add (hw.pow 2)).div_const 2
  have heq : (1:ℝ)/2/(√2/2) = √2/2 := by
    rw [div_eq_iff (by positivity : (√2/2:ℝ) ≠ 0)]
    linarith only [sq2]
  conv_rhs => rw [← heq]
  apply (hl.div hratio (by positivity)).congr'
  filter_upwards [hpos] with z hz
  change (1+w z^2)/2/(delta (e z)/k z) = w z/delta (e z)
  have hk' := (P z).k0
  field_simp
  linarith only [(P z).base]

end Iarn4.Sharp
end

/-! ## 05 · UpEstimate -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Iarn4.Sharp.Up
open ReadoutBounds Real Filter Topology
variable {c : ℝ}

def gain (c e R s k w : ℝ) := √(2*(s+(1-w)*R)*c*(delta e / k)^7)
def floorCost (w : ℝ) := (1-w^2)/(1+w^2)

namespace Bad
variable (z : Bad c)

theorem rootRegret (hc : 0 < c) (hd : 0 < delta z.e)
    (G : ReadoutBounds.Group z.k z.h) (hf : G.Fits z.e z.R z.s z.g) :
    gain c z.e z.R z.s z.k z.w * √(z.k*G.cost) ≤ z.s * |G.M-z.A| / z.k^3 := by
  let T := z.s+(1-z.w)*z.R
  have ht : 0 < T := add_pos_of_pos_of_nonneg z.P.s0
    (mul_nonneg (sub_nonneg.mpr z.P.w1.le) z.P.R0)
  have hk := z.P.k0
  have hs := z.P.s0
  have hd' : 0 ≤ z.k*G.cost := mul_nonneg hk.le G.nonneg
  have hreg := sharp_regret z.P z.hg G.nonneg (G.upper z.P) hf
  have h : 2*T*c*delta z.e^7*G.cost ≤ z.s^2*(G.M-z.A)^2 := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left z.bad.le (show 0 ≤ 2*T by positivity)) G.nonneg
    change 2*T*z.g*G.cost ≤ _ at hreg
    linarith only [hh,hreg]
  apply le_of_sq_le_sq _ (by positivity)
  change (√(2*T*c*(delta z.e / z.k)^7)*√(z.k*G.cost))^2 ≤ _
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt hd',div_pow,div_pow,mul_pow,sq_abs]
  field_simp
  exact h

theorem highCost : floorCost z.w ≤ z.k*z.H.cost := by
  have hw := z.P.w0
  have hfloor : 1-z.w^2 ≤ 2*z.w*z.H.cost := by
    apply le_of_mul_le_mul_left _ hw
    linarith only [z.H.cost_floor z.P,
      mul_le_mul_of_nonneg_right (z.H.Pmax z.P) z.H.nonneg]
  unfold floorCost
  rw [div_le_iff₀ (by positivity)]
  linarith only [hfloor,congrArg (fun x : ℝ => x*z.H.cost) z.P.base]

theorem estimate (hc : 0 < c) (hd : 0 < delta z.e) :
    gain c z.e z.R z.s z.k z.w * (√z.D + √(floorCost z.w)) ≤ z.s * z.Q := by
  have hL := z.rootRegret hc hd z.L z.fl
  have hH := z.rootRegret hc hd z.H z.fh
  rw [abs_of_nonpos (sub_nonpos.mpr z.lo)] at hL
  rw [abs_of_nonneg (sub_nonneg.mpr z.hi)] at hH
  have hu := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt z.highCost)
    (show 0 ≤ gain c z.e z.R z.s z.k z.w from sqrt_nonneg _)
  have hw := mul_le_mul_of_nonneg_left (z.H.upper z.P) z.P.s0.le
  unfold Q D
  rw [mul_add]
  apply (add_le_add hL (hu.trans hH)).trans
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [hw]) (pow_nonneg z.P.k0.le _)

theorem costL : z.L.t*(1-z.L.l.p) ≤ z.D*den z.L.l.p z.h z.a := by
  have h := mul_nonneg (mul_nonneg z.P.k0.le
      (mul_nonneg (sub_pos.mpr z.L.t1).le z.L.r.D0)) z.plus.1.le
  unfold D ReadoutBounds.Group.cost
  linarith only [h,congrArg (fun x : ℝ => z.L.t*x) z.plus.2.1]

theorem costR : (1-z.L.t)*(1-z.L.r.p) ≤ z.D*den z.L.r.p (-z.h) z.b := by
  have h := mul_nonneg (mul_nonneg z.P.k0.le
      (mul_nonneg z.L.t0.le z.L.l.D0)) z.minus.1.le
  unfold D ReadoutBounds.Group.cost
  linarith only [h,congrArg (fun x : ℝ => (1-z.L.t)*x) z.minus.2.1]

theorem costEq :
    z.D = z.L.t*(1-z.L.l.p)/den z.L.l.p z.h z.a +
      (1-z.L.t)*(1-z.L.r.p)/den z.L.r.p (-z.h) z.b := by
  rw [← z.plus.2.1, ← z.minus.2.1, ← mul_assoc _ _ (den _ _ _),
      mul_div_cancel_right₀ _ z.plus.1.ne', ← mul_assoc _ _ (den _ _ _),
      mul_div_cancel_right₀ _ z.minus.1.ne']
  unfold D ReadoutBounds.Group.cost
  ring
end Bad

def rc : ℝ := (1-ec)/2
def Cgain (c : ℝ) := √(2*(rc+rc)*c*(√2/2)^7)

theorem rc_pos : 0 < rc := by unfold rc; linarith only [ec_lt]
theorem cgain_pos (hc : 0 < c) : 0 < Cgain c := by
  unfold Cgain
  have := rc_pos
  positivity

theorem lastStep {h X Y : ℝ} (hc : 0 < c) (hh : |h| ≤ ec)
    (hx : 0 < X) (hx' : X < 1) (hy : 0 < Y) (hy' : Y < 1)
    (est : Cgain c * (√(J h X Y)+1) ≤ rc*((X*Y)/8)) : c ≤ Cbin := by
  have hs := rc_pos
  have hb : B*rc = 2 := by unfold B rc ec; linarith only [sqrt2sq]
  have hv := pow_le_pow_left₀ (mul_nonneg (cgain_pos hc).le
    (add_nonneg (Real.sqrt_nonneg _) zero_le_one)) est 2
  unfold Cgain at hv
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hv
  have hb' : c*(√2/2)^7 ≤ C h X Y := by
    unfold C
    rw [le_div_iff₀ (by have := B_pos; positivity)]
    apply le_of_mul_le_mul_left _ (pow_pos hs 2)
    linarith only [hv,
      congrArg (fun r : ℝ => r * rc * c * (√2/2)^7 * (1+√(J h X Y))^2) hb]
  have hc' := mul_le_mul_of_nonneg_left (hb'.trans (C_le hh hx hx' hy hy'))
    (show 0 ≤ (√2)^7 by positivity)
  rw [← mul_assoc, mul_comm (√2^7) c, mul_assoc, ← mul_pow,
    show √2*(√2/2) = 1 by linarith only [sqrt2sq], one_pow, mul_one] at hc'
  exact hc'

theorem bounded_limit {α : Type} {f : Ultrafilter α} (x : α → ℝ) {u v : ℝ}
    (hx : ∀ᶠ z in (f : Filter α), u ≤ x z ∧ x z ≤ v) :
    ∃ a, u ≤ a ∧ a ≤ v ∧ Tendsto x (f : Filter α) (𝓝 a) := by
  obtain ⟨a, ha, hf⟩ := isCompact_Icc.ultrafilter_le_nhds' (f.map x)
    (show Set.Icc u v ∈ f.map x from hx)
  exact ⟨a,ha.1,ha.2,hf⟩

end Iarn4.Sharp.Up
end

/-! ## 06 · UpLimits -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Iarn4.Sharp.Up
open ReadoutBounds Real Filter Topology
variable {c : ℝ} {f : Ultrafilter (Bad c)}

theorem point_limits (he : Tendsto Bad.e (f : Filter (Bad c)) (𝓝[<] ec)) :
    Tendsto Bad.k (f : Filter (Bad c)) (𝓝 0) ∧
    Tendsto Bad.w (f : Filter (Bad c)) (𝓝 0) ∧
    Tendsto (fun z : Bad c => gain c z.e z.R z.s z.k z.w) (f : Filter (Bad c)) (𝓝 (Cgain c)) ∧
    ∃ h, |h| ≤ ec ∧ Tendsto Bad.h (f : Filter (Bad c)) (𝓝 h) := by
  obtain ⟨hr, hs, hk, hw, hd, _⟩ := point_limit he Bad.P
    (fun z => ((z.L.positive z.P).le.trans z.lo))
    (fun z => z.hi.trans (z.H.upper z.P))
  refine ⟨hk,hw,?_,?_⟩
  · have hR : Tendsto (fun z : Bad c => z.s+(1-z.w)*z.R) (f : Filter _) (𝓝 (rc+rc)) := by
      simpa [rc] using hs.add (((tendsto_const_nhds (x := (1:ℝ))).sub hw).mul hr)
    exact ((((tendsto_const_nhds (x := (2:ℝ))).mul hR).mul (tendsto_const_nhds (x := c))).mul
      (hd.pow 7)).sqrt
  obtain ⟨h,_,_,hh⟩ := bounded_limit (f := f) Bad.h (u := -1) (v := 1)
    (Eventually.of_forall fun z => abs_le.mp (by linarith only [z.P.hbound,z.P.k0]))
  have hb := le_of_tendsto_of_tendsto (hh.abs.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hr))
    hr (Eventually.of_forall Bad.hh)
  refine ⟨h,?_,hh⟩
  apply le_of_mul_le_mul_right _ (show 0 < 1-(1-ec)/2 by linarith only [ec_pos])
  unfold ec at *
  linarith only [hb,sqrt2sq]

theorem cut_limits {H a p : Bad c → ℝ} {h : ℝ}
    (hk : Tendsto Bad.k (f : Filter (Bad c)) (𝓝 0))
    (hh : Tendsto H (f : Filter (Bad c)) (𝓝 h)) (hh' : h < 1/2)
    (h0 : ∀ z, 0 ≤ a z) (hp : ∀ z, 0 < p z ∧ p z < 1)
    (hden : ∀ z, 0 < den (p z) (H z) (a z))
    (heq : ∀ z, 4*p z = z.k^2*num (p z) (H z) (a z)) :
    Tendsto p (f : Filter (Bad c)) (𝓝 0) ∧
    ∃ u, 0 ≤ u ∧ Tendsto a (f : Filter (Bad c)) (𝓝 u) := by
  obtain ⟨u,hu,_,ha⟩ := bounded_limit (f := f) a (u := 0) (v := 4) (by
    filter_upwards [hh.eventually (gt_mem_nhds hh')] with z hz
    refine ⟨h0 z,?_⟩
    have hd := hden z
    unfold den at hd
    linarith only [hd,(hp z).2,mul_le_mul_of_nonneg_right (le_of_lt hz) (h0 z)])
  obtain ⟨v,_,_,hv⟩ := bounded_limit (f := f) p (u := 0) (v := 1)
    (Eventually.of_forall fun z => ⟨(hp z).1.le, (hp z).2.le⟩)
  have hlim := (hk.pow 2).mul (((((tendsto_const_nhds (x := (1:ℝ))).add hv).add
    (hh.mul ha)).pow 2).sub (ha.pow 2))
  have hz := tendsto_nhds_unique ((tendsto_const_nhds (x := (4:ℝ))).mul hv)
    (hlim.congr' (Eventually.of_forall fun z => (heq z).symm))
  have hv0 : v = 0 := by linarith only [hz]
  exact ⟨hv0 ▸ hv, u, hu, ha⟩

theorem neutral_width {a b t h : ℝ} (hn : t*a=(1-t)*b) :
    ((1+(0:ℝ)^2)^2-t*num 0 h a-(1-t)*num 0 (-h) b)/8 =
      ((1-h)*a*((1+h)*b))/8 := by
  unfold num
  linear_combination ((1-h^2)*(a-b)-2*h)/8 * hn

theorem width_limit {h a b t : ℝ}
    (hw : Tendsto Bad.w (f : Filter (Bad c)) (𝓝 0))
    (hh : Tendsto Bad.h (f : Filter (Bad c)) (𝓝 h))
    (ha : Tendsto Bad.a (f : Filter (Bad c)) (𝓝 a))
    (hb : Tendsto Bad.b (f : Filter (Bad c)) (𝓝 b))
    (ht : Tendsto (fun z : Bad c => z.L.t) (f : Filter (Bad c)) (𝓝 t))
    (hl : Tendsto (fun z : Bad c => z.L.l.p) (f : Filter (Bad c)) (𝓝 0))
    (hr : Tendsto (fun z : Bad c => z.L.r.p) (f : Filter (Bad c)) (𝓝 0)) :
    t*a=(1-t)*b ∧ Tendsto Bad.Q (f : Filter (Bad c)) (𝓝 (((1-h)*a*((1+h)*b))/8)) := by
  have h1 : Tendsto (fun _ : Bad c => (1:ℝ)) (f : Filter _) (𝓝 1) := tendsto_const_nhds
  have hn := tendsto_nhds_unique (ht.mul ha) (((h1.sub ht).mul hb).congr'
    (Eventually.of_forall fun z => z.neu.symm))
  have hu := (((h1.add hl).add (hh.mul ha)).pow 2).sub (ha.pow 2)
  have hv := (((h1.add hr).add (hh.neg.mul hb)).pow 2).sub (hb.pow 2)
  have hlim := ((((h1.add (hw.pow 2)).pow 2).sub (ht.mul hu)).sub
    ((h1.sub ht).mul hv)).div_const 8
  refine ⟨hn,?_⟩
  rw [← neutral_width (h := h) hn]
  exact hlim.congr' (Eventually.of_forall fun z => z.width.symm)

theorem cost_limit {Q : ℝ} (hc : 0 < c)
    (he : Tendsto Bad.e (f : Filter (Bad c)) (𝓝[<] ec))
    (hw : Tendsto Bad.w (f : Filter (Bad c)) (𝓝 0))
    (hg : Tendsto (fun z : Bad c => gain c z.e z.R z.s z.k z.w)
      (f : Filter (Bad c)) (𝓝 (Cgain c)))
    (hq : Tendsto Bad.Q (f : Filter (Bad c)) (𝓝 Q)) :
    ∃ D, 0 ≤ D ∧ Tendsto Bad.D (f : Filter (Bad c)) (𝓝 D) ∧
      Cgain c * (√D + 1) ≤ rc*Q := by
  have hs : Tendsto Bad.s (f : Filter (Bad c)) (𝓝 rc) :=
    (point_limit he Bad.P (fun z => ((z.L.positive z.P).le.trans z.lo))
      (fun z => z.hi.trans (z.H.upper z.P))).2.1
  have h1 : Tendsto (fun _ : Bad c => (1:ℝ)) (f : Filter _) (𝓝 1) := tendsto_const_nhds
  have hF : Tendsto (fun z : Bad c => √(floorCost z.w)) (f : Filter _) (𝓝 1) := by
    simpa [floorCost] using (((h1.sub (hw.pow 2)).div (h1.add (hw.pow 2))
      (by norm_num)).sqrt)
  have hev : ∀ᶠ z in (f : Filter (Bad c)), z.e < ec := he.eventually (eventually_mem_nhdsWithin)
  have hlim := (hs.mul hq).div hg (cgain_pos hc).ne'
  obtain ⟨D,hD,_,hd⟩ := bounded_limit (f := f) Bad.D (u := 0)
    (v := (rc*Q/Cgain c+1)^2) (by
      filter_upwards [hev,hg.eventually (lt_mem_nhds (cgain_pos hc)),
        hlim.eventually (gt_mem_nhds (lt_add_one _))] with z ze zg hlim'
      have hD : 0 ≤ z.D := mul_nonneg z.P.k0.le z.L.nonneg
      refine ⟨hD,?_⟩
      have hh := (le_div_iff₀' zg).mpr (z.estimate hc (delta_pos ze))
      have hh' : √z.D ≤ rc*Q/Cgain c+1 :=
        (le_add_of_nonneg_right (sqrt_nonneg _)).trans (hh.trans hlim'.le)
      exact (sq_sqrt hD).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) hh' 2))
  refine ⟨D,hD,hd,?_⟩
  exact le_of_tendsto_of_tendsto (hg.mul (hd.sqrt.add hF)) (hs.mul hq)
    (hev.mono fun z ze => z.estimate hc (delta_pos ze))

end Iarn4.Sharp.Up
end

/-! ## 07 · Up -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Iarn4.Sharp
open ReadoutBounds Real Filter Topology
namespace Up
variable {c : ℝ} {f : Ultrafilter (Bad c)}

theorem cost_formula {h a b t X Y : ℝ} (hX : X = (1-h)*a) (hY : Y = (1+h)*b)
    (hn : t*a=(1-t)*b) (hh : |h| ≤ ec)
    (hx : 0 < X) (hy : 0 < Y) :
    t*(1-0)/den 0 h a + (1-t)*(1-0)/den 0 (-h) b = J h X Y := by
  have hu : 0 < 1-h := by linarith only [(abs_le.mp hh).2,ec_lt]
  have hv : 0 < 1+h := by linarith only [(abs_le.mp hh).1,ec_lt]
  have he : 0 < (1-h)*Y+(1+h)*X := by positivity
  have hmix : t*((1-h)*Y+(1+h)*X) = (1-h)*Y := by
    rw [hX,hY]
    linear_combination (1-h)*(1+h)*hn
  have hmix' : (1-t)*((1-h)*Y+(1+h)*X) = (1+h)*X := by linarith only [hmix]
  have hl : den 0 h a = 1-X := by unfold den; rw [hX]; ring
  have hr : den 0 (-h) b = 1-Y := by unfold den; rw [hY]; ring
  unfold J
  rw [hl,hr,eq_div_iff he.ne',add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,
    sub_zero,mul_one,mul_one,hmix,hmix']

/- Bound both denominators away from zero at a limiting shape. Neither
   endpoint can have a vanishing weight once the width has positive limit. -/
theorem interior_cost {h a b t D : ℝ}
    (hh : Tendsto Bad.h (f : Filter (Bad c)) (𝓝 h))
    (ha : Tendsto Bad.a (f : Filter (Bad c)) (𝓝 a))
    (hb : Tendsto Bad.b (f : Filter (Bad c)) (𝓝 b))
    (ht : Tendsto (fun z : Bad c => z.L.t) (f : Filter (Bad c)) (𝓝 t))
    (hl : Tendsto (fun z : Bad c => z.L.l.p) (f : Filter (Bad c)) (𝓝 0))
    (hr : Tendsto (fun z : Bad c => z.L.r.p) (f : Filter (Bad c)) (𝓝 0))
    (hd : Tendsto Bad.D (f : Filter (Bad c)) (𝓝 D))
    (hd0 : 0 ≤ D) (ht0 : 0 < t) (ht1 : t < 1)
    (hn : t*a=(1-t)*b) (hh0 : |h| ≤ ec)
    (hx : 0 < (1-h)*a) (hy : 0 < (1+h)*b) :
    (1-h)*a < 1 ∧ (1+h)*b < 1 ∧ D = J h ((1-h)*a) ((1+h)*b) := by
  have h1 : Tendsto (fun _ : Bad c => (1:ℝ)) (f : Filter _) (𝓝 1) := tendsto_const_nhds
  have dl := (h1.add hl).sub ((h1.sub hh).mul ha)
  have dr := (h1.add hr).sub ((h1.sub hh.neg).mul hb)
  have ll := ht.mul (h1.sub hl)
  have rr := (h1.sub ht).mul (h1.sub hr)
  have H₁ := le_of_tendsto_of_tendsto ll (hd.mul dl) (Eventually.of_forall Bad.costL)
  have H₂ := le_of_tendsto_of_tendsto rr (hd.mul dr) (Eventually.of_forall Bad.costR)
  have hx' : (1-h)*a < 1 := by
    by_contra! hge
    linarith only [H₁,ht0,mul_nonpos_of_nonneg_of_nonpos hd0 (sub_nonpos.mpr hge)]
  have hy' : (1+h)*b < 1 := by
    by_contra! hge
    linarith only [H₂,ht1,mul_nonpos_of_nonneg_of_nonpos hd0 (sub_nonpos.mpr hge)]
  refine ⟨hx',hy',?_⟩
  have hlim := (ll.div dl (by linarith only [hx'])).add (rr.div dr (by linarith only [hy']))
  have hval := tendsto_nhds_unique hd (hlim.congr' (Eventually.of_forall fun z => z.costEq.symm))
  exact hval.trans (cost_formula rfl rfl hn hh0 hx hy)

theorem impossible (hc : Cbin < c) (he : Tendsto Bad.e (f : Filter (Bad c)) (𝓝[<] ec)) :
    False := by
  have hc0 : 0 < c :=
    lt_trans (show 0 < Cbin by unfold Cbin; have := Cstar_pos; positivity) hc
  obtain ⟨hk,hw,hgain,h,hh,th⟩ := point_limits he
  have hpos : 0 < 1-h := by linarith only [(abs_le.mp hh).2,ec_lt]
  have hneg : 0 < 1+h := by linarith only [(abs_le.mp hh).1,ec_lt]
  obtain ⟨hl,a,ha,ta⟩ := cut_limits (p := fun z => z.L.l.p) (a := Bad.a)
    hk th (by linarith only [(abs_le.mp hh).2,ec_lt])
    (fun z => div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) z.P.k0.le)
    (fun z => ⟨z.L.l.p0,z.L.l.p1⟩) (fun z => z.plus.1) (fun z => z.plus.2.2)
  obtain ⟨hr,b,hb,tb⟩ := cut_limits (p := fun z => z.L.r.p) (a := Bad.b)
    hk th.neg (by linarith only [(abs_le.mp hh).1,ec_lt])
    (fun z => div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) z.P.k0.le)
    (fun z => ⟨z.L.r.p0,z.L.r.p1⟩) (fun z => z.minus.1) (fun z => z.minus.2.2)
  obtain ⟨t,ht0,ht1,tt⟩ := bounded_limit (f := f) (fun z => z.L.t)
    (u := 0) (v := 1) (Eventually.of_forall fun z => ⟨z.L.t0.le,z.L.t1.le⟩)
  obtain ⟨hn,hq⟩ := width_limit hw th ta tb tt hl hr
  obtain ⟨D,hd,td,est⟩ := cost_limit hc0 he hw hgain hq
  have hprod := lt_of_lt_of_le (mul_pos (cgain_pos hc0)
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg D) zero_lt_one)) est
  have ha' : 0 < a := ha.lt_of_ne (by
    intro hz
    rw [← hz] at hprod
    simp at hprod)
  have hb' : 0 < b := hb.lt_of_ne (by
    intro hz
    rw [← hz] at hprod
    simp at hprod)
  have ht0' : 0 < t := ht0.lt_of_ne (by
    intro hz
    rw [← hz] at hn
    linarith only [hn,hb'])
  have ht1' : t < 1 := ht1.lt_of_ne (by
    intro hz
    rw [hz] at hn
    linarith only [hn,ha'])
  have hx := mul_pos hpos ha'
  have hy := mul_pos hneg hb'
  obtain ⟨hx',hy',hval⟩ := interior_cost th ta tb tt hl hr td hd ht0' ht1' hn hh hx hy
  rw [hval] at est
  exact (not_le.mpr hc) (lastStep hc0 hh hx hx' hy hy' est)

end Up

open Up in
theorem binary_upper {c : ℝ} (hc : Cbin < c) :
    ∀ᶠ e in 𝓝[<] ec, ∀ (R s A k h w g : ℝ) (L H : ReadoutBounds.Group k h),
      ReadoutBounds.Point e R s A k h w → |h| *(1-R) ≤ R → 0 < g → L.M ≤ A →
      A ≤ H.M → L.Fits e R s g → H.Fits e R s g → g ≤ c * delta e ^ 7 := by
  by_contra hn
  let F := comap (Bad.e (c := c)) (𝓝[<] ec)
  have hF : F.NeBot := by
    rw [← frequently_true_iff_neBot]
    unfold F
    rw [frequently_comap]
    apply (not_eventually.mp hn).mono
    intro e he
    push Not at he
    obtain ⟨R,s,A,k,h,w,g,L,H,P,hh,hg,lo,hi,fl,fh,hbad⟩ := he
    obtain ⟨z,hz⟩ := orient L H P hh hg lo hi fl fh hbad
    exact ⟨z,hz,trivial⟩
  exact impossible (f := Ultrafilter.of F) hc (tendsto_iff_comap.mpr (Ultrafilter.of_le F))

end Iarn4.Sharp
end

/-! ## 08 · Middle -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Iarn4.Sharp
open ReadoutBounds Real Filter Topology
variable {e R T s g k h w A : ℝ}

def Estimate (e g : ℝ) : Prop :=
  ∃ R s A k h w, Point e R s A k h w ∧ 0 ≤ A ∧ A ≤ w ∧
   16*(s+(1-w)*R)*(1-w^2)*g ≤ s^2*w^3

def Finish (e : ℝ) : Prop := ∀ {Y : Type} [Fintype Y] {R T s g : ℝ},
  0 < e → e < 1/2 → 0 < R → |T| ≤ R → R ≤ e →
  0 < s → R^2+s^2 = e^2 → 0 < g → 0 < 1-e-R-s →
  ∀ (m d D : Y → ℝ),
  (∀ i, m i ≤ 1 ∧ 0 < m i ∧ 1 ≤ 2*m i*D i+(m i)^2 ∧ 0 < D i ∧
    2*((1-R)*m i-T*d i) ≤ (1-e-R-s)*(1+(m i)^2-(d i)^2)) →
  (∀ i j, ∃ X H Z : ℝ, |H| ≤ X ∧ X^2+Z^2 = e^2 ∧
    g*D i+(m i-1)*(X-R)+d i*(H-T)+s-Z ≤ 0 ∧
    g*D j+(m j-1)*(X-R)+d j*(H-T)+s-Z ≤ 0) →
  (¬ ∃ x y : ℝ, Inward R T x y ∧ ∀ i, (m i-(1-R/s))*x+d i*y < 0) →
  Estimate e g




/- The normalized contact value k lies strictly between zero and one.
   Take the smaller root of 2w = k(1+w²). -/
private theorem contactPoint
    (he : 0 < e) (he' : e < 1/2) (hR : 0 < R) (hT : |T| ≤ R) (hRe : R ≤ e)
    (hs : 0 < s) (hcircle : R^2+s^2 = e^2) (hgap : 0 < 1-e-R-s) :
    ∃ w, Point e R s (1-R/s) ((1-e-R-s)/(1-R)) (T/(1-R)) w := by
  let k := (1-e-R-s)/(1-R)
  have hR' : 0 < 1-R := by linarith only [he', hRe]
  have hk0 : 0 < k := div_pos hgap hR'
  have hk1 : k < 1 := (div_lt_one hR').mpr (by linarith only [he, hs])
  have hcontact : 1-e-R-s = k*(1-R) := (div_mul_cancel₀ _ hR'.ne').symm
  have hh : |T/(1-R)| ≤ 1-k := by
    rw [abs_div, abs_of_pos hR', div_le_iff₀ hR']
    linarith only [hT, hRe, hs, hcontact]
  let z := Real.sqrt (1-k^2)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz' : z^2 = 1-k^2 := Real.sq_sqrt (by nlinarith only [hk0, hk1])
  have hden : 0 < 1+z := by linarith only [hz]
  refine ⟨k/(1+z), he, hR.le, hs, hcircle, hcontact, ?_, hk0, hh, div_pos hk0 hden,
    (div_lt_one hden).mpr (by linarith only [hk1, hz]), ?_⟩
  · rw [sub_sub_cancel, div_mul_cancel₀ _ hs.ne']
  · change 2*(k/(1+z)) = k*(1+(k/(1+z))^2)
    field_simp
    nlinarith only [hz']

private def StrictInward (R T x y : ℝ) : Prop :=
  (T = R → y < x) ∧ (-T = R → -y < x)

/- The two faces cannot both be active at a positive radius. -/
private theorem strictMode (hR : 0 < R) (T : ℝ) :
    (∀ x y, StrictInward R T x y) ∨
    (∃ c f : ℝ, (c ≠ 0 ∨ f ≠ 0) ∧ (∀ x y, StrictInward R T x y → c*x+f*y < 0) ∧
      (∀ x y, c*x+f*y = -1 → StrictInward R T x y)) := by
  by_cases hp : T = R
  · have hn : -T ≠ R := by linarith only [hp, hR]
    refine Or.inr ⟨-1, 1, Or.inl (by norm_num), fun x y h => ?_, fun x y h => ?_⟩
    · linarith only [h.1 hp]
    · exact ⟨fun _ => by linarith only [h], fun heq => (hn heq).elim⟩
  by_cases hn : -T = R
  · refine Or.inr ⟨-1, -1, Or.inl (by norm_num), fun x y h => ?_, fun x y h => ?_⟩
    · linarith only [h.2 hn]
    · exact ⟨fun heq => (hp heq).elim, fun _ => by linarith only [h]⟩
  exact Or.inl fun _ _ => ⟨fun heq => (hp heq).elim, fun heq => (hn heq).elim⟩

/- The supporting tangent bounds the change in the circle ordinate.
   Spending at most half the strict margin gD permits a positive radial shift. -/
private theorem shiftCut {m d D X H Z δ : ℝ}
    (hR : 0 < R) (hs : 0 < s) (hcircle : R^2+s^2 = e^2) (hX : X^2+Z^2 = e^2)
    (hm : m ≤ 1) (hδ : 0 < δ) (hcost : 2*(R/s)*δ ≤ g*D)
    (h : g*D+(m-1)*(X-R)+d*(H-T)+s-Z ≤ 0) :
    (m-(1-R/s))*(X-R+δ)+d*(H-T) < 0 := by
  have ht : R/s*(X-R) ≤ s-Z := by
    apply le_of_mul_le_mul_right _ hs
    rw [mul_right_comm, div_mul_cancel₀ _ hs.ne']
    nlinarith only [hX, hcircle, sq_nonneg (X-R), sq_nonneg (Z-s)]
  linarith only [h, ht, hcost, mul_pos (div_pos hR hs) hδ,
    mul_le_mul_of_nonneg_right hm hδ.le]

theorem middle : Finish e := by
  intro Y _ R T s g he he' hR hT hRe hs hcircle hg hgap m d D hc hpairs hnod
  let A := 1-R/s
  let k := (1-e-R-s)/(1-R)
  let h := T/(1-R)
  obtain ⟨w, hpoint⟩ := contactPoint he he' hR hT hRe hs hcircle hgap
  have hp : ∀ i j, ∃ x y, StrictInward R T x y ∧
      (m i-A)*x+d i*y < 0 ∧ (m j-A)*x+d j*y < 0 := by
    intro i j
    obtain ⟨X,H,Z,hH,hX,hi,hj⟩ := hpairs i j
    have hD (l : Y) : 0 < g*D l := mul_pos hg (hc l).2.2.2.1
    let δ := min (g*D i) (g*D j) / (2*(R/s))
    have hden : 0 < 2*(R/s) := by positivity
    have hδ : 0 < δ := div_pos (lt_min (hD i) (hD j)) hden
    have hmin : 2*(R/s)*δ = min (g*D i) (g*D j) := mul_div_cancel₀ _ hden.ne'
    refine ⟨X-R+δ, H-T, ?_, shiftCut hR hs hcircle hX (hc i).1 hδ ?_ hi,
      shiftCut hR hs hcircle hX (hc j).1 hδ ?_ hj⟩
    · exact ⟨fun hT' => by linarith only [hT', hδ, (abs_le.mp hH).2],
        fun hT' => by linarith only [hT', hδ, (abs_le.mp hH).1]⟩
    · exact hmin.le.trans (min_le_left _ _)
    · exact hmin.le.trans (min_le_right _ _)
  have hn : ¬ ∃ x y, StrictInward R T x y ∧ ∀ i, (m i-A)*x+d i*y < 0 := by
    rintro ⟨x, y, hxy, hall⟩
    exact hnod ⟨x, y, ⟨fun ht => (hxy.1 ht).le, fun ht => (hxy.2 ht).le⟩, hall⟩
  obtain ⟨⟨i,j,a,ha,ha',had,hal⟩, ⟨u,v,b,hb,hb',hbd,hbh⟩⟩ :=
    bracket (fun i => m i-A) d (StrictInward R T) hp hn (strictMode hR T)

  have hD' (i : Y) : 0 < D i := (hc i).2.2.2.1
  have group (i j : Y) (t : ℝ) (ht : 0 < t) (ht' : t < 1)
      (hd : t*d i+(1-t)*d j=0) :
      let M := t*m i+(1-t)*m j
      0 < M ∧ M ≤ w ∧
      (s+(1-w)*R)*(1-w^2)*g ≤ s^2*M*(M-A)^2 := by
    let M := t*m i+(1-t)*m j
    let cost := t*D i+(1-t)*D j
    have hu := sub_pos.mpr ht'
    have mp : 0 < M := add_pos (mul_pos ht (hc i).2.1) (mul_pos hu (hc j).2.1)
    have dp : 0 < cost := add_pos (mul_pos ht (hD' i)) (mul_pos hu (hD' j))
    have bound (l : Y) : (1-k*w)*(m l-w) ≤ h*d l := by
      apply support (hc l).1 hpoint.k0.le hpoint.w1.le hpoint.hbound hpoint.base
      have hn : 0 < 1-R := by linarith only [hRe,he']
      field_simp
      linarith only [(hc l).2.2.2.2]
    have hp : 0 < 1-k*w := by
      have h1 : k ≤ 1 := by linarith only [hpoint.hbound,abs_nonneg h]
      nlinarith only [h1,hpoint.w0,hpoint.w1]
    have mw : M ≤ w := by
      apply le_of_mul_le_mul_left _ hp
      unfold M
      linarith only [mul_le_mul_of_nonneg_left (bound i) ht.le,
        mul_le_mul_of_nonneg_left (bound j) hu.le,congrArg (fun z : ℝ => h*z) hd]
    have tang (l : Y) : 2*M-m l-m l*M^2 ≤ 2*M^2*D l := by
      apply le_of_mul_le_mul_left _ (hc l).2.1
      linarith only [sq_nonneg (M-m l),
        mul_le_mul_of_nonneg_left (hc l).2.2.1 (sq_nonneg M)]
    have dmin : 1-w^2 ≤ 2*M*cost := by
      have hM : 1-M^2 ≤ 2*M*cost := by
        apply le_of_mul_le_mul_left _ mp
        have hmt : M = t*m i+(1-t)*m j := rfl
        unfold cost
        linarith only [mul_le_mul_of_nonneg_left (tang i) ht.le,
          mul_le_mul_of_nonneg_left (tang j) hu.le,hmt,congrArg (fun z => z*M^2) hmt]
      nlinarith only [mp,mw,hM]
    have regret : 2*(s+(1-w)*R)*g*cost ≤ s^2*(M-A)^2 := by
      apply sharp_regret hpoint hg dp.le mw
      obtain ⟨X,H,Z,_,hX,hi,hj⟩ := hpairs i j
      refine ⟨X,Z,hX,?_⟩
      have hdd : (t*d i+(1-t)*d j)*(H-T) = 0 := by rw [hd,zero_mul]
      unfold M cost
      linarith only [hdd,mul_nonpos_of_nonneg_of_nonpos ht.le hi,
        mul_nonpos_of_nonneg_of_nonpos hu.le hj]
    refine ⟨mp,mw,?_⟩
    have hc' := mul_pos (add_pos hs (mul_pos (sub_pos.mpr hpoint.w1) hR)) hg
    change _ ≤ s^2*M*(M-A)^2
    linarith only [mul_le_mul_of_nonneg_left dmin hc'.le,
      mul_le_mul_of_nonneg_left regret mp.le]
  let L := a*m i+(1-a)*m j
  let H := b*m u+(1-b)*m v
  obtain ⟨lp,lw,gl⟩ := group i j a ha ha' had
  obtain ⟨hp,hw,gh⟩ := group u v b hb hb' hbd
  have lo : L ≤ A := by unfold L; linarith only [hal]
  have hi : A ≤ H := by unfold H; linarith only [hbh]
  change 0 < L at lp
  change L ≤ w at lw
  change H ≤ w at hw
  change _ ≤ s^2*L*(L-A)^2 at gl
  change _ ≤ s^2*H*(H-A)^2 at gh
  refine ⟨R,s,A,k,h,w,hpoint,lp.le.trans lo,hi.trans hw,?_⟩
  rcases le_total (3*w) (4*A) with hj | hj
  · have hr : 16*(H-A)^2 ≤ w^2 := by
      nlinarith only [hi,hw,hj,hpoint.w0, mul_nonneg
        (show 0 ≤ w-4*(H-A) by linarith only [hw,hj])
        (show 0 ≤ w+4*(H-A) by linarith only [hi,hpoint.w0])]
    linarith only [gh,mul_le_mul_of_nonneg_left hr (mul_nonneg (sq_nonneg s) (show 0 ≤ H from (lp.le.trans lo).trans hi)),
      mul_le_mul_of_nonneg_left hw (mul_nonneg (sq_nonneg s) (sq_nonneg w))]
  · have hr : 16*(L-A)^2 ≤ (3*w-4*L)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ 3*w-4*A by linarith only [hj])
        (show 0 ≤ 3*w+4*A-8*L by linarith only [lo,hj])]
    have bnd : 16*L*(L-A)^2 ≤ w^3 := by
      linarith only [mul_le_mul_of_nonneg_left hr lp.le,
        mul_nonneg (sub_nonneg.mpr lw) (sq_nonneg (w-4*L))]
    linarith only [gl,mul_le_mul_of_nonneg_left bnd (sq_nonneg s)]

end Iarn4.Sharp
end

/-! ## 09 · Limit -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Iarn4.Sharp
open Real Filter Topology

theorem upper_two {c : ℝ} (hc : Cbin < c) :
    ∀ᶠ e in 𝓝[<] ec, G 2 e / delta e^7 < c := by
  obtain ⟨b,hb,hb'⟩ := exists_between hc
  filter_upwards [binary_upper hb,
    (eventually_gt_nhds ec_pos).filter_mono nhdsWithin_le_nhds,
    show ∀ᶠ e in 𝓝[<] ec, e < ec from self_mem_nhdsWithin] with e cap he he'
  have h := pow_pos (delta_pos he') 7
  have h0 : 0 < Cbin := mul_pos (by positivity) Cstar_pos
  exact lt_of_le_of_lt ((div_le_iff₀ h).mpr
    (Extract.bound (mul_pos (h0.trans hb) h) he he' cap)) hb'

private structure BadAny (c : ℝ) where
  e : ℝ
  g : ℝ
  R : ℝ
  s : ℝ
  A : ℝ
  k : ℝ
  h : ℝ
  w : ℝ
  P : ReadoutBounds.Point e R s A k h w
  ha : 0 ≤ A
  hb : A ≤ w
  bd : 16*(s+(1-w)*R)*(1-w^2)*g ≤ s^2*w^3
  bad : c*delta e^3 < g

theorem envelope {c : ℝ} (hc : Ctri < c) :
    ∀ᶠ e in 𝓝[<] ec, ∀ g, 0 < g → Estimate e g → g ≤ c * delta e^3 := by
  by_contra hn
  let l := comap (BadAny.e (c := c)) (𝓝[<] ec)
  have hl : l.NeBot := by
    rw [← frequently_true_iff_neBot]
    unfold l
    rw [frequently_comap]
    apply (not_eventually.mp hn).mono
    intro e h
    push Not at h
    obtain ⟨g,_,⟨R,s,A,k,y,w,P,a,b,d⟩,h⟩ := h
    exact ⟨⟨e,g,R,s,A,k,y,w,P,a,b,d,h⟩,rfl,trivial⟩
  have he : Tendsto BadAny.e l (𝓝[<] ec) := tendsto_comap
  obtain ⟨hr,hs,_,hw,_,hw'⟩ := point_limit he (fun i => i.P) (fun i => i.ha) (fun i => i.hb)
  let r := (1-ec)/2
  have h1 : Tendsto (fun i : BadAny c => 16*(i.s+(1-i.w)*i.R)*(1-i.w^2)*c) l
      (𝓝 (16*(r+(1-0)*r)*(1-(0:ℝ)^2)*c)) :=
    ((tendsto_const_nhds.mul (hs.add ((tendsto_const_nhds.sub hw).mul hr))).mul
      (tendsto_const_nhds.sub (hw.pow 2))).mul tendsto_const_nhds
  have h2 := (hs.pow 2).mul (hw'.pow 3)
  have left : 16*(r+(1-0)*r)*(1-(0:ℝ)^2)*c ≤ r^2*(√2/2)^3 := by
    apply le_of_tendsto_of_tendsto h1 h2
    filter_upwards [he.eventually (show ∀ᶠ e in 𝓝[<] ec, e < ec from self_mem_nhdsWithin)]
      with i hi
    have p := i.P
    have hh : 0 < 16*(i.s+(1-i.w)*i.R)*(1-i.w^2) :=
      mul_pos (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg p.s0
        (mul_nonneg (sub_nonneg.mpr p.w1.le) p.R0))) (by nlinarith only [p.w0,p.w1])
    change _ ≤ i.s^2*(i.w/delta i.e)^3
    rw [div_pow,← mul_div_assoc, le_div_iff₀ (pow_pos (delta_pos hi) 3)]
    linarith only [i.bd,mul_lt_mul_of_pos_left i.bad hh]
  have hr0 : 0 < r := by unfold r; linarith only [ec_lt]
  have heq : r*(√2/2)^3 = 32*Ctri := by
    unfold r Ctri ec
    linear_combination (-(√2)^2+2*√2-2)/16 * sqrt2sq
  linarith only [left, congrArg (fun z => r*z) heq,mul_lt_mul_of_pos_left hc hr0]


end Iarn4.Sharp
end

/-! ## 10 · Game -/

set_option autoImplicit false
noncomputable section
namespace Iarn4.Sharp
variable {I : Type} [Fintype I]

def Loss (X Y P Q : I → ℝ) : ℝ := ∑ j, (X j*P j+Y j*Q j)
def Aff (P Q : I → ℝ) : ℝ := ∑ j, Real.sqrt (P j*Q j)
def Primal (X Y : I → ℝ) (a b c f : ℝ) : Prop := ∃ P Q : I → ℝ,
  (∀ i, 0 ≤ P i) ∧ (∀ i, 0 ≤ Q i) ∧ ∑ i, P i = a ∧ ∑ i, Q i = b ∧
  Loss X Y P Q ≤ c ∧ f ≤ Aff P Q
def Better (X Y : I → ℝ) (a b c f : ℝ) : Prop := ∃ P Q : I → ℝ,
  (∀ i, 0 ≤ P i) ∧ (∀ i, 0 ≤ Q i) ∧ ∑ i, P i = a ∧ ∑ i, Q i = b ∧
  Loss X Y P Q < c ∧ f < Aff P Q
structure Costs (X Y : I → ℝ) : Prop where
  xb : ∀ i, 0 ≤ X i ∧ X i ≤ 1
  yb : ∀ i, 0 ≤ Y i ∧ Y i ≤ 1
  x0 : ∃ i, X i = 0
  y0 : ∃ i, Y i = 0
structure Dual (X Y : I → ℝ) (a b c f u v z : ℝ) : Prop where
  hu : 0 ≤ u
  hv : 0 ≤ v
  hz : 0 ≤ z
  prod : ∀ i, 1 ≤ (u+z*X i)*(v+z*Y i)
  bd : a*u+b*v+c*z ≤ 2*f

end Iarn4.Sharp
end

/-! ## 11 · Dual -/

/-!
# A single loss constraint and its supporting functional

Use the cone of exact retained masses, upper bounds on total loss, and
upper bounds on minus twice the root affinity. Its interior would allow a
strict improvement in both inequalities at the prescribed masses.
-/

set_option autoImplicit false
noncomputable section
namespace Iarn4.Sharp
open Real Filter Topology
variable {I : Type} [Fintype I] {X Y : I → ℝ} {a b c f u v z : ℝ}

namespace DualProof

private abbrev Quad := ℝ × ℝ × ℝ × ℝ

private def cone (X Y : I → ℝ) : Set Quad :=
  {x | ∃ P Q : I → ℝ, (∀ i, 0 ≤ P i) ∧ (∀ i, 0 ≤ Q i) ∧
    ∑ i, P i = x.1 ∧ ∑ i, Q i = x.2.1 ∧
    Loss X Y P Q ≤ x.2.2.1 ∧ -2 * Aff P Q ≤ x.2.2.2}

private theorem root_scale {k : ℝ} (hk : 0 ≤ k) (p q : ℝ) :
    √(k*p*(k*q)) = k*√(p*q) := by
  rw [show k*p*(k*q) = k^2*(p*q) by ring, sqrt_mul (sq_nonneg _), sqrt_sq hk]

private theorem root_mix {p q r s k l : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    k*√(p*q) + l*√(r*s) ≤ √((k*p+l*r)*(k*q+l*s)) := by
  rw [← root_scale hk, ← root_scale hl]
  have h := Light.sum_sqrt_product ![k*p,l*r] ![k*q,l*s]
    (by intro i; fin_cases i <;> simp <;> positivity)
    (by intro i; fin_cases i <;> simp <;> positivity)
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h
  exact h

private theorem mix {x y : Quad} (hx : x ∈ cone X Y) (hy : y ∈ cone X Y)
    {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) : k • x + l • y ∈ cone X Y := by
  obtain ⟨P,Q,hp,hq,hpa,hqb,hc,hf⟩ := hx
  obtain ⟨R,S,hr,hs,hra,hsb,hd,hg⟩ := hy
  let U := fun i => k*P i+l*R i
  let V := fun i => k*Q i+l*S i
  refine ⟨U,V,fun i => add_nonneg (mul_nonneg hk (hp i)) (mul_nonneg hl (hr i)),
    fun i => add_nonneg (mul_nonneg hk (hq i)) (mul_nonneg hl (hs i)),?_,?_,?_,?_⟩
  · change ∑ i, U i = k*x.1+l*y.1
    simp only [U,Finset.sum_add_distrib,← Finset.mul_sum,hpa,hra]
  · change ∑ i, V i = k*x.2.1+l*y.2.1
    simp only [V,Finset.sum_add_distrib,← Finset.mul_sum,hqb,hsb]
  · refine le_trans (b := k*Loss X Y P Q + l*Loss X Y R S) ?_
      (add_le_add (mul_le_mul_of_nonneg_left hc hk) (mul_le_mul_of_nonneg_left hd hl))
    simp only [Loss,Finset.mul_sum,← Finset.sum_add_distrib]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    unfold U V
    ring
  · have ha : k*Aff P Q + l*Aff R S ≤ Aff U V := by
      simp only [Aff,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => root_mix (hp i) (hq i) (hr i) (hs i) hk hl
    change -2*Aff U V ≤ k*x.2.2.2+l*y.2.2.2
    linarith only [ha,mul_le_mul_of_nonneg_left hf hk,mul_le_mul_of_nonneg_left hg hl]

private theorem orthant (h : Costs X Y) {p q r s : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) : (p,q,r,s) ∈ cone X Y := by
  classical
  obtain ⟨i,hi⟩ := h.x0
  obtain ⟨j,hj⟩ := h.y0
  let P := fun t => if t = i then p else 0
  let Q := fun t => if t = j then q else 0
  refine ⟨P,Q,fun t => by unfold P; split <;> simp [hp],
    fun t => by unfold Q; split <;> simp [hq],by simp [P],by simp [Q],?_,?_⟩
  · have x (t : I) : X t * P t = 0 := by
      by_cases ht : t = i <;> simp [P,ht,hi]
    have y (t : I) : Y t * Q t = 0 := by
      by_cases ht : t = j <;> simp [Q,ht,hj]
    simpa only [Loss,x,y,zero_add,Finset.sum_const_zero] using hr
  · have ha : 0 ≤ Aff P Q := Finset.sum_nonneg fun _ _ => sqrt_nonneg _
    exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2:ℝ) ≤ 0) ha).trans hs

private theorem atom (X Y : I → ℝ) (i : I) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p,q,X i*p+Y i*q,-2*√(p*q)) ∈ cone X Y := by
  classical
  let P := fun t => if t = i then p else 0
  let Q := fun t => if t = i then q else 0
  refine ⟨P,Q,fun t => by unfold P; split <;> simp [hp],
    fun t => by unfold Q; split <;> simp [hq],by simp [P],by simp [Q],?_,?_⟩
  · unfold Loss
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [P,Q]
    · intro t _ ht
      simp [P,Q,ht]
  · unfold Aff
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [P,Q]
    · intro t _ ht
      simp [P,Q,ht]

private theorem has_interior (hc : Costs X Y) : (interior (cone X Y)).Nonempty := by
  let s : Set Quad := {x | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2}
  have hopen : IsOpen s := by
    have h1 : IsOpen {x : Quad | 0 < x.1} := isOpen_lt continuous_const (by fun_prop)
    have h2 : IsOpen {x : Quad | 0 < x.2.1} := isOpen_lt continuous_const (by fun_prop)
    have h3 : IsOpen {x : Quad | 0 < x.2.2.1} := isOpen_lt continuous_const (by fun_prop)
    have h4 : IsOpen {x : Quad | 0 < x.2.2.2} := isOpen_lt continuous_const (by fun_prop)
    exact h1.inter (h2.inter (h3.inter h4))
  have sub : s ⊆ cone X Y := by
    rintro x ⟨h1,h2,h3,h4⟩
    exact orthant hc h1.le h2.le h3.le h4.le
  exact ⟨(1,1,1,1),interior_maximal sub hopen ⟨one_pos,one_pos,one_pos,one_pos⟩⟩

private theorem outside (hn : ¬ Better X Y a b c f) :
    (a,b,c,-2*f) ∉ interior (cone X Y) := by
  intro h
  let path (t : ℝ) : Quad := (a,b,c-t,-2*f-t)
  have hpath : Tendsto path (𝓝[>] 0) (𝓝 (a,b,c,-2*f)) := by
    have hcont : Continuous path := by unfold path; fun_prop
    simpa only [path,sub_zero] using hcont.continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto
  have htpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hmem' : ∀ᶠ t in 𝓝[>] (0:ℝ), path t ∈ cone X Y := hpath (mem_interior_iff_mem_nhds.mp h)
  obtain ⟨t,ht,hmem⟩ := (htpos.and hmem').exists
  obtain ⟨P,Q,hp,hq,hpa,hqb,hc,hf⟩ := hmem
  change 0 < t at ht
  change Loss X Y P Q ≤ c-t at hc
  change -2*Aff P Q ≤ -2*f-t at hf
  exact hn ⟨P,Q,hp,hq,hpa,hqb,by linarith only [hc,ht],by linarith only [hf,ht]⟩

/-- The supporting functional is nonnegative on every ray of the cone. -/
private theorem support (hc : Costs X Y) (hn : ¬ Better X Y a b c f) :
    ∃ L : StrongDual ℝ Quad, L ≠ 0 ∧ L (a,b,c,-2*f) ≤ 0 ∧ ∀ y ∈ cone X Y, 0 ≤ L y := by
  have hconv : Convex ℝ (cone X Y) := fun _ hx _ hy _ _ hk hl _ => mix hx hy hk hl
  obtain ⟨F,hF,h⟩ := geometric_hahn_banach_of_nonempty_interior_point
    hconv (outside hn) (has_interior hc)
  have hz : (0 : Quad) ∈ cone X Y := orthant hc le_rfl le_rfl le_rfl le_rfl
  have hp : 0 ≤ F (a,b,c,-2*f) := (map_zero F).symm.le.trans (h 0 hz)
  refine ⟨-F,neg_ne_zero.mpr hF,neg_nonpos.mpr hp,?_⟩
  intro y hy
  apply neg_nonneg.mpr
  by_contra! hpos
  change 0 < F y at hpos
  let k := F (a,b,c,-2*f) / F y + 1
  have hk : 0 ≤ k := add_nonneg (div_nonneg hp hpos.le) zero_le_one
  have hky : k • y ∈ cone X Y := by
    simpa using mix hy hz hk (le_refl (0:ℝ))
  have hk' := h _ hky
  rw [map_smul,smul_eq_mul] at hk'
  unfold k at hk'
  rw [add_mul,div_mul_cancel₀ _ hpos.ne'] at hk'
  linarith only [hk',hpos]

private theorem coefficients (L : StrongDual ℝ Quad) (p q r s : ℝ) :
    L (p,q,r,s) = p*L (1,0,0,0) + q*L (0,1,0,0) + r*L (0,0,1,0) + s*L (0,0,0,1) := by
  have h : (p,q,r,s) = p • ((1,0,0,0) : Quad) + q • ((0,1,0,0) : Quad) +
      r • ((0,0,1,0) : Quad) + s • ((0,0,0,1) : Quad) := by
    ext <;> simp
  rw [h,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  rfl

private theorem product_test {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → 2*√(p*q) ≤ A*p+B*q) :
    1 ≤ A*B := by
  have ht := h ((B+1)^2) ((A+1)^2) (sq_nonneg _) (sq_nonneg _)
  rw [← mul_pow,sqrt_sq (by positivity)] at ht
  by_contra! hu
  have hp := mul_pos (sub_pos.mpr hu) (show 0 < 2+A+B by positivity)
  linarith only [hp,ht]

private theorem normalize (hc : Costs X Y) (ha : 0 < a) (hb : 0 < b) (hp : 0 < c)
    (L : StrongDual ℝ Quad) (hL : L ≠ 0) (h : L (a,b,c,-2*f) ≤ 0)
    (hpos : ∀ y ∈ cone X Y, 0 ≤ L y) :
    ∃ u v z, Dual X Y a b c f u v z := by
  let U := L (1,0,0,0)
  let V := L (0,1,0,0)
  let Z := L (0,0,1,0)
  let D := L (0,0,0,1)
  have hu : 0 ≤ U := hpos _ (orthant hc zero_le_one le_rfl le_rfl le_rfl)
  have hv : 0 ≤ V := hpos _ (orthant hc le_rfl zero_le_one le_rfl le_rfl)
  have hz : 0 ≤ Z := hpos _ (orthant hc le_rfl le_rfl zero_le_one le_rfl)
  have hd : 0 ≤ D := hpos _ (orthant hc le_rfl le_rfl le_rfl zero_le_one)
  rw [coefficients] at h
  change a*U+b*V+c*Z+(-2*f)*D ≤ 0 at h
  have hd' : 0 < D := by
    by_contra! hle
    have de : D = 0 := le_antisymm hle hd
    rw [de,mul_zero,add_zero] at h
    have ua := mul_nonneg ha.le hu
    have vb := mul_nonneg hb.le hv
    have zc := mul_nonneg hp.le hz
    have ue : U = 0 := (mul_eq_zero.mp (show a*U = 0 by linarith only [ua,vb,zc,h])).resolve_left ha.ne'
    have ve : V = 0 := (mul_eq_zero.mp (show b*V = 0 by linarith only [ua,vb,zc,h])).resolve_left hb.ne'
    have ze : Z = 0 := (mul_eq_zero.mp (show c*Z = 0 by linarith only [ua,vb,zc,h])).resolve_left hp.ne'
    apply hL
    apply ContinuousLinearMap.ext
    rintro ⟨p,q,r,s⟩
    rw [coefficients]
    change p*U+q*V+r*Z+s*D = 0
    simp [ue,ve,ze,de]
  refine ⟨U/D,V/D,Z/D,div_nonneg hu hd,div_nonneg hv hd,div_nonneg hz hd,?_,?_⟩
  · intro i
    have xi := (hc.xb i).1
    have yi := (hc.yb i).1
    apply product_test (by positivity) (by positivity)
    intro p q hP hQ
    have ht := hpos _ (atom X Y i hP hQ)
    rw [coefficients] at ht
    change 0 ≤ p*U+q*V+(X i*p+Y i*q)*Z+(-2*√(p*q))*D at ht
    field_simp
    linarith only [ht]
  · field_simp
    linarith only [h]
end DualProof

theorem separator (hc : Costs X Y) (ha : 0 < a) (hb : 0 < b) (hp : 0 < c)
    (hn : ¬ Better X Y a b c f) : ∃ u v z, Dual X Y a b c f u v z := by
  obtain ⟨L,hL,h,hpos⟩ := DualProof.support hc hn
  exact DualProof.normalize hc ha hb hp L hL h hpos

namespace DualProof

/-- Equality determines both weighted contributions, even on empty bins. -/
private theorem scalar {A B p q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hab : 1 ≤ A*B) :
    2*√(p*q) ≤ A*p+B*q ∧
      (A*p+B*q ≤ 2*√(p*q) → A*p = √(p*q) ∧ B*q = √(p*q)) := by
  have hsq : (2*√(p*q))^2 + (A*p-B*q)^2 ≤ (A*p+B*q)^2 := by
    rw [mul_pow,sq_sqrt (mul_nonneg hp hq)]
    linarith only [mul_le_mul_of_nonneg_right hab (mul_nonneg hp hq)]
  have h : 2*√(p*q) ≤ A*p+B*q := le_of_sq_le_sq
    (by linarith only [hsq,sq_nonneg (A*p-B*q)]) (by positivity)
  refine ⟨h,fun h' => ?_⟩
  rw [le_antisymm h h'] at hsq
  have he : A*p-B*q = 0 := by nlinarith only [hsq]
  constructor <;> linarith only [he,h,h']

variable {P Q : I → ℝ}

private theorem saturation (hc : Costs X Y) (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i)
    (hpa : ∑ i, P i = a) (hqb : ∑ i, Q i = b)
    (hloss : Loss X Y P Q ≤ c) (haff : f ≤ Aff P Q) (d : Dual X Y a b c f u v z) :
    a*u+b*v+c*z = 2*f ∧ Aff P Q = f ∧
      ∀ i, (u+z*X i)*P i = √(P i*Q i) ∧ (v+z*Y i)*Q i = √(P i*Q i) := by
  let price i := (u+z*X i)*P i + (v+z*Y i)*Q i
  let root i := 2*√(P i*Q i)
  have hm (i : I) := scalar (add_nonneg d.hu (mul_nonneg d.hz (hc.xb i).1))
    (add_nonneg d.hv (mul_nonneg d.hz (hc.yb i).1)) (hP i) (hQ i) (d.prod i)
  have h1 : ∑ i, price i = a*u+b*v+Loss X Y P Q*z := by
    rw [← hpa,← hqb]
    simp only [Loss,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold price
    ring
  have h2 : ∑ i, root i = 2*Aff P Q := (Finset.mul_sum _ _ _).symm
  have h3 : ∑ i, root i ≤ ∑ i, price i := Finset.sum_le_sum fun i _ => (hm i).1
  have h4 := mul_le_mul_of_nonneg_right hloss d.hz
  have h5 : ∑ i, price i ≤ ∑ i, root i := by linarith only [h1,h2,h4,d.bd,haff]
  refine ⟨by linarith only [h1,h2,h3,h4,d.bd,haff],
    by linarith only [h1,h2,h3,h4,d.bd,haff],fun i => (hm i).2 ?_⟩
  change price i ≤ root i
  by_contra! lt
  exact (not_lt.mpr h5) (Finset.sum_lt_sum (fun j _ => (hm j).1) ⟨i,Finset.mem_univ _,lt⟩)

private theorem touch {p q x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h1 : (u+z*x)*p = √(p*q)) (h2 : (v+z*y)*q = √(p*q)) :
    u*p + v*q ≤ √(p*q)*(1+u*v) := by
  have hleft : u*p ≤ √(p*q) := by
    rw [← h1]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hz hx)) hp
  have hright : v*q ≤ √(p*q) := by
    rw [← h2]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hz hy)) hq
  rcases (sqrt_nonneg (p*q)).eq_or_lt with he | he
  · rw [← he,zero_mul]
    linarith only [he,hleft,hright]
  · apply le_of_mul_le_mul_right _ he
    have hab := mul_nonneg (sub_nonneg.mpr hleft) (sub_nonneg.mpr hright)
    have hs := congrArg (fun x : ℝ => x*(u*v)) (sq_sqrt (mul_nonneg hp hq))
    linarith only [hab,hs]

/-- If two multipliers for the loss differ, the equality equations make
the vector of root products proportional to the entire corresponding row. -/
private theorem compare_row {S : I → ℝ} {U Z : ℝ}
    (ha : 0 < a) (hpa : ∑ i, P i = a) (hs : ∑ i, S i = f)
    (h : ∀ i, (u+z*X i)*P i = S i) (h' : ∀ i, (U+Z*X i)*P i = S i) :
    (Z = z → U = u) ∧ (Z ≠ z → ∀ i, a*S i = f*P i) := by
  constructor
  · rintro rfl
    apply mul_right_cancel₀ ha.ne'
    rw [← hpa,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linarith only [h i,h' i]
  · intro hne
    have eq (i : I) : (Z-z)*S i = (Z*u-z*U)*P i := by
      linear_combination -Z * h i + z * h' i
    have eq' : (Z-z)*f = (Z*u-z*U)*a := by
      rw [← hs,← hpa,Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => eq i
    intro i
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination a * eq i - P i * eq'

private theorem unique (ha : 0 < a) (hb : 0 < b) (hf : f < √(a*b)) (hf0 : 0 < f)
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i)
    (hpa : ∑ i, P i = a) (hqb : ∑ i, Q i = b) (haff : Aff P Q = f)
    {U V Z : ℝ}
    (sat : ∀ i, (u+z*X i)*P i = √(P i*Q i) ∧ (v+z*Y i)*Q i = √(P i*Q i))
    (sat' : ∀ i, (U+Z*X i)*P i = √(P i*Q i) ∧ (V+Z*Y i)*Q i = √(P i*Q i)) :
    U = u ∧ V = v ∧ Z = z := by
  unfold Aff at haff
  obtain ⟨hu,h1⟩ := compare_row ha hpa haff (fun i => (sat i).1) (fun i => (sat' i).1)
  obtain ⟨hv,h2⟩ := compare_row hb hqb haff (fun i => (sat i).2) (fun i => (sat' i).2)
  by_cases hz : Z = z
  · exact ⟨hu hz,hv hz,hz⟩
  have pos : ∃ i, 0 < √(P i*Q i) := by
    by_contra! hn
    exact hf0.not_ge (haff.symm.le.trans (Finset.sum_nonpos fun i _ => hn i))
  obtain ⟨i,hi⟩ := pos
  have hi' : 0 < P i*Q i := sqrt_pos.mp hi
  have he : a*b*(P i*Q i) = f^2*(P i*Q i) := by
    calc
      _ = a*√(P i*Q i)*(b*√(P i*Q i)) := by
        rw [mul_mul_mul_comm a _ b _,← sq,sq_sqrt (mul_nonneg (hP i) (hQ i))]
      _ = _ := by rw [h1 hz i,h2 hz i]; ring
  have hf' := pow_lt_pow_left₀ hf hf0.le (by norm_num : (2:ℕ) ≠ 0)
  rw [sq_sqrt (mul_nonneg ha.le hb.le)] at hf'
  exact (hf'.ne' (mul_right_cancel₀ hi'.ne' he)).elim

end DualProof

/-- At a feasible contact the bound is attained. The inequality involving
the two mass coefficients holds for an arbitrary finite outcome set. -/
theorem dual_tight (hc : Costs X Y) (ha : 0 < a) (hb : 0 < b) (hp : 0 < c)
    (hf : f < Real.sqrt (a*b)) (p : Primal X Y a b c f) (d : Dual X Y a b c f u v z) :
    a*u+b*v+c*z = 2*f ∧ a*u+b*v ≤ f*(1+u*v) ∧
    ∀ U V Z, Dual X Y a b c f U V Z → U=u ∧ V=v ∧ Z=z := by
  obtain ⟨P,Q,hP,hQ,hpa,hqb,hloss,haff⟩ := p
  obtain ⟨ht,he,sat⟩ := DualProof.saturation hc hP hQ hpa hqb hloss haff d
  refine ⟨ht,?_,?_⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      DualProof.touch (hP i) (hQ i) (hc.xb i).1 (hc.yb i).1 d.hz (sat i).1 (sat i).2)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,hpa,hqb] at h
    unfold Aff at he
    rw [he,mul_comm u a,mul_comm v b] at h
    exact h
  · intro U V Z d'
    have hu : 0 < u := by
      obtain ⟨i,hi⟩ := hc.x0
      have hm := d.prod i
      rw [hi,mul_zero,add_zero] at hm
      exact d.hu.lt_of_ne (by intro hz; rw [← hz,zero_mul] at hm; linarith)
    have hf0 : 0 < f := by
      linarith only [ht,mul_pos ha hu,mul_nonneg hb.le d.hv,mul_nonneg hp.le d.hz]
    have sat' := (DualProof.saturation hc hP hQ hpa hqb hloss haff d').2.2
    exact DualProof.unique ha hb hf hf0 hP hQ hpa hqb he sat sat'

end Iarn4.Sharp
end

/-! ## 12 · Opt -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Iarn4.Sharp
open Real Filter Topology

namespace Game
open Iarn4.Binary (Zone S F)
open Set
variable {I J : Type} [Fintype I] [Fintype J]
variable {X Y : I → J → ℝ} {l : I → ℝ} {e r t g : ℝ}

def Works (e r t g : ℝ) (X Y : I → J → ℝ) (l : I → ℝ) :=
  Zone e r t ∧ 0 ≤ g ∧ ∀ i, Primal (X i) (Y i) (1-r+t) (1-r-t) (l i+g) (F e r)
def Minimum (e r t g : ℝ) (X Y : I → J → ℝ) (l : I → ℝ) :=
  Works e r t g X Y l ∧ ∀ R T G, Works e R T G X Y l → g ≤ G

abbrev Box (J : Type) := (J → Icc (0 : ℝ) 1) × (J → Icc (0 : ℝ) 1)
def InBox (X Y : J → ℝ) (a b c f : ℝ) (pq : Box J) :=
  (∑ j, (pq.1 j : ℝ)) = a ∧ (∑ j, (pq.2 j : ℝ)) = b ∧
  Loss X Y (fun j => pq.1 j) (fun j => pq.2 j) ≤ c ∧
  f ≤ Aff (fun j => pq.1 j) (fun j => pq.2 j)
theorem boxed {X Y : J → ℝ} {a b c f : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    Primal X Y a b c f ↔ ∃ pq, InBox X Y a b c f pq := by
  constructor
  · rintro ⟨P,Q,hP,hQ,hp,hq,h⟩
    have up (j : J) := (Finset.single_le_sum (s:=Finset.univ)
      (fun k _ => hP k) (Finset.mem_univ j)).trans (hp.le.trans ha)
    have uq (j : J) := (Finset.single_le_sum (s:=Finset.univ)
      (fun k _ => hQ k) (Finset.mem_univ j)).trans (hq.le.trans hb)
    exact ⟨⟨fun j => ⟨P j,hP j,up j⟩,fun j => ⟨Q j,hQ j,uq j⟩⟩,hp,hq,h⟩
  · rintro ⟨pq,hp,hq,h⟩
    exact ⟨_,_,fun j => (pq.1 j).property.1,fun j => (pq.2 j).property.1,hp,hq,h⟩

omit [Fintype I] in
theorem opt (he : 0 < e) (hc : e < 1/2) (cost : ∀ i, Costs (X i) (Y i))
    (hl : ∀ i, 0 ≤ l i) : ∃ r t g, Minimum e r t g X Y l := by
  classical
  have cl (i : I) : IsClosed {x : ℝ × ℝ × ℝ | ∃ pq, InBox (X i) (Y i)
      (1-x.1+x.2.1) (1-x.1-x.2.1) (l i+x.2.2) (F e x.1) pq} := by
    let V := {z : (ℝ × ℝ × ℝ) × Box J | InBox (X i) (Y i)
      (1-z.1.1+z.1.2.1) (1-z.1.1-z.1.2.1) (l i+z.1.2.2) (F e z.1.1) z.2}
    have closed : IsClosed V := by
      unfold V InBox Loss Aff F S
      simp only [Set.ofPred_and]
      exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
        ((isClosed_eq (by fun_prop) (by fun_prop)).inter
         ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))))
    convert isClosedMap_fst_of_compactSpace V closed using 1
    ext x
    constructor
    · rintro ⟨pq,h⟩; exact ⟨(x,pq),h,rfl⟩
    · rintro ⟨⟨x,pq⟩,h,rfl⟩; exact ⟨pq,h⟩
  let K := (Icc ((0:ℝ),-e,(0:ℝ)) (e,e,(2:ℝ))) ∩
    {x | |x.2.1| ≤ x.1 ∧ ∀ i, ∃ pq, InBox (X i) (Y i)
      (1-x.1+x.2.1) (1-x.1-x.2.1) (l i+x.2.2) (F e x.1) pq}
  have hK : IsCompact K := by
    apply isCompact_Icc.inter_right
    rw [Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_iInter cl)
  have inside (r t g : ℝ) (h : Works e r t g X Y l) (h2 : g ≤ 2) : (r,t,g) ∈ K := by
    have ht := abs_le.mp (h.1.left.trans h.1.right)
    exact ⟨⟨⟨h.1.r0,ht.1,h.2.1⟩,h.1.right,ht.2,h2⟩,h.1.left,
      fun i => (boxed h.1.a1 h.1.b1).mp (h.2.2 i)⟩
  have start : Works e 0 0 2 X Y l := by
    refine ⟨⟨he,hc,by simp,he.le⟩,by norm_num,?_⟩
    intro i
    obtain ⟨j,_⟩ := (cost i).x0
    let P := fun k : J => if k=j then (1:ℝ) else 0
    refine ⟨P,P,fun k => by unfold P; split <;> norm_num,fun k => by unfold P; split <;> norm_num,
      by simp [P],by simp [P],?_,?_⟩
    · simp [Loss,P,Finset.sum_add_distrib]
      linarith only [(cost i).xb j |>.2,(cost i).yb j |>.2,hl i]
    · have e0 : F e 0 ≤ 1 := by unfold F S; linarith only [he, sqrt_nonneg (e^2-0^2)]
      apply e0.trans
      apply le_trans _ (Finset.single_le_sum (f:=fun k => √(P k*P k)) (fun _ _ => sqrt_nonneg _) (Finset.mem_univ j))
      simp [P]
  obtain ⟨⟨r,t,g⟩,hm,mm⟩ := hK.exists_isMinOn ⟨_,inside 0 0 2 start le_rfl⟩
    (show Continuous (fun x : ℝ × ℝ × ℝ => x.2.2) by fun_prop).continuousOn
  have z : Zone e r t := ⟨he,hc,hm.2.1,hm.1.2.1⟩
  refine ⟨r,t,g,⟨z,hm.1.1.2.2,fun i => (boxed z.a1 z.b1).mpr (hm.2.2 i)⟩,?_⟩
  intro R T G h
  rcases le_total G 2 with h'|h'
  · exact mm (inside R T G h h')
  · exact le_trans (show g ≤ 2 from hm.1.2.2.2) h'

theorem noBetter (h : Minimum e r t g X Y l) (hg : 0 < g)
    {R T : ℝ} (z : Zone e R T)
    (hb : ∀ i, Better (X i) (Y i) (1-R+T) (1-R-T) (l i+g) (F e R)) : False := by
  classical
  choose P Q hp hq ha hc hloss hf using hb
  let m := fun i => Loss (X i) (Y i) (P i) (Q i)-l i
  let E := insert (0 : ℝ) (Finset.univ.image m)
  have h0 : (0:ℝ) ∈ E := Finset.mem_insert_self _ _
  obtain ⟨G,hG,hmax⟩ := E.exists_max_image id ⟨_,h0⟩
  have lt : G < g := by
    rcases Finset.mem_insert.mp hG with f|f
    · rwa [f]
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp f
    unfold m; linarith only [hloss i]
  apply (not_le.mpr lt)
  apply h.2 R T G
  refine ⟨z,hmax _ h0,fun i => ⟨_,_,hp i,hq i,ha i,hc i,?_,(hf i).le⟩⟩
  have le : m i ≤ G := hmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem m (Finset.mem_univ i)))
  unfold m at le
  linarith only [le]

end Game

end Iarn4.Sharp
end

/-! ## 13 · Pay -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Iarn4.Sharp
open Real Filter Topology
namespace Game
open Binary (S F Zone M D Dir)
variable {J : Type} [Fintype J] {X Y P Q : J → ℝ} {e r t u v z l g : ℝ}

theorem primary (hc : Costs X Y) (f : Fit e r t P Q) :
    Primal X Y (1-r+t) (1-r-t) (Loss X Y P Q) (F e r) := by
  obtain ⟨_,_,_,_,p,q,hp,hq,ha,hb,hf⟩ := f
  exact ⟨p,q,fun i => (hp i).1,fun i => (hq i).1,ha,hb,
    Finset.sum_le_sum fun i _ => add_le_add
      (mul_le_mul_of_nonneg_left (hp i).2 (hc.xb i).1)
      (mul_le_mul_of_nonneg_left (hq i).2 (hc.yb i).1),hf⟩

theorem append_zero {p X : J → ℝ} {a : ℝ}
    (ha : ∑ i, p i = a) (ha' : a ≤ 1) (hz : ∃ i, X i = 0) :
    ∃ P : J → ℝ, (∀ i, p i ≤ P i) ∧ ∑ i, P i = 1 ∧
      (∑ i, X i*P i) = ∑ i, X i*p i := by
  classical
  obtain ⟨j,hj⟩ := hz
  refine ⟨fun i => p i+if i=j then 1-a else 0, ?_, ?_, ?_⟩
  · intro i
    apply le_add_of_nonneg_right
    split <;> linarith only [ha']
  · simp [Finset.sum_add_distrib,ha]
  · simp [mul_add,Finset.sum_add_distrib,hj]

theorem readout (h : Zone e r t) (hc : Costs X Y)
    (p : Primal X Y (1-r+t) (1-r-t) l (F e r)) :
    ∃ P Q, Fit e r t P Q ∧ Loss X Y P Q ≤ l := by
  obtain ⟨x,y,hx,hy,a,b,hl,hf⟩ := p
  obtain ⟨U,hU,sU,lU⟩ := append_zero a h.a1 hc.x0
  obtain ⟨V,hV,sV,lV⟩ := append_zero b h.b1 hc.y0
  refine ⟨U,V,⟨fun i => (hx i).trans (hU i),fun i => (hy i).trans (hV i),sU,sV,
    x,y,fun i => ⟨hx i,hU i⟩,fun i => ⟨hy i,hV i⟩,a,b,hf⟩,?_⟩
  simp only [Loss,Finset.sum_add_distrib,lU,lV]
  simpa only [Loss,Finset.sum_add_distrib] using hl

private theorem price {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 ≤ a*b)
    (hd : 0 ≤ u) (hf : 0 ≤ v) : 2*√(u*v) ≤ a*u+b*v := by
  have h1 : 4*(u*v) ≤ 4*(a*b)*(u*v) := by
    linarith only [mul_le_mul_of_nonneg_right hab (mul_nonneg hd hf)]
  have h2 : (2*√(u*v))^2 ≤ (a*u+b*v)^2 := by
    nlinarith only [sq_sqrt (mul_nonneg hd hf),sq_nonneg (a*u-b*v),h1]
  nlinarith only [h2,add_nonneg (mul_nonneg ha hd) (mul_nonneg hb hf)]

theorem transfer {R T : ℝ} (hc : Costs X Y)
    (d : Dual X Y (1-r+t) (1-r-t) (l+g) (F e r) u v z)
    (p : Primal X Y (1-R+T) (1-R-T) l (F e R)) :
    g*(z/2)+(M u v-1)*(R-r)+D u v*(T-t)+S e r-S e R ≤ 0 := by
  obtain ⟨P,Q,hP,hQ,ha,hb,hl,hr⟩ := p
  have h1 := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    price (add_nonneg d.hu (mul_nonneg d.hz (hc.xb i).1))
      (add_nonneg d.hv (mul_nonneg d.hz (hc.yb i).1)) (d.prod i) (hP i) (hQ i)
  have h2 : (∑ i, ((u+z*X i)*P i+(v+z*Y i)*Q i)) =
      (1-R+T)*u+(1-R-T)*v+Loss X Y P Q*z := by
    rw [← ha,← hb]
    simp only [Loss,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h2,← Finset.mul_sum] at h1
  have h3 := d.bd
  unfold M D
  unfold F Aff at hr
  unfold F at h3
  linarith only [h3,h1,hr,mul_le_mul_of_nonneg_right hl d.hz]

omit [Fintype J] in
theorem properties (w : Zone e r t) (hc : Costs X Y) (hl : 0 < l)
    (d : Dual X Y (1-r+t) (1-r-t) l (F e r) u v z) :
    M u v < 1 ∧ 0 < M u v ∧ 1 ≤ 2*M u v*(z/2)+(M u v)^2 ∧ 0 < z ∧ 0 < F e r := by
  obtain ⟨i,hi⟩ := hc.x0
  obtain ⟨j,hj⟩ := hc.y0
  have p := d.prod i
  have q := d.prod j
  rw [hi,mul_zero,add_zero] at p
  rw [hj,mul_zero,add_zero] at q
  have hu : 0 < u := lt_of_le_of_ne d.hu (by intro h; rw [← h,zero_mul] at p; norm_num at p)
  have hv : 0 < v := lt_of_le_of_ne d.hv (by intro h; rw [← h,mul_zero] at q; norm_num at q)
  have ha : 0 < 1-r+t := w.a0
  have hb : 0 < 1-r-t := w.b0
  have hz : 0 < z := by
    rcases d.hz.eq_or_lt with h|h
    · rw [← h,zero_mul,add_zero] at p
      have h' : F e r < √((1-r+t)*(1-r-t)) := w.gap
      linarith only [price d.hu d.hv p ha.le hb.le,d.bd,h',mul_nonneg hl.le d.hz]
    exact h
  have hf : 0 < F e r := by
    linarith only [mul_pos ha hu,mul_pos hb hv,mul_pos hl hz,d.bd]
  refine ⟨?_,by unfold M; positivity,?_,hz,hf⟩
  · apply lt_of_mul_lt_mul_right _ hf.le
    unfold M
    linarith only [mul_pos hl hz,d.bd,
      mul_le_mul_of_nonneg_right (show F e r ≤ 1-r+t from w.aF) d.hu,
      mul_le_mul_of_nonneg_right (show F e r ≤ 1-r-t from w.bF) d.hv]
  · unfold M
    linarith only [p,q,sq_nonneg (u-v),
      mul_le_mul_of_nonneg_left (hc.yb i).2 (mul_pos hu hz).le,
      mul_le_mul_of_nonneg_left (hc.xb j).2 (mul_pos hv hz).le]

end Game

end Iarn4.Sharp
end

/-! ## 14 · Improve -/

/-!
# Strict improvement of one row

Keep the quadratic remainder of the circle in the test for a bad dual
certificate. The test is closed jointly in the step and the certificate.
At step zero it is excluded by the strict direction hypothesis, so the
same holds on a neighbourhood by compactness of the certificate box.
-/

set_option autoImplicit false
noncomputable section
namespace Iarn4.Sharp
open Real Filter Topology Iarn4.Binary
variable {J : Type} {X Y : J → ℝ} {e r t c x y : ℝ}

namespace Improvement

private def grad (x y u v : ℝ) := (M u v-1)*x + D u v*y

private def bad (X Y : J → ℝ) (e r t c x y l u v w : ℝ) : Prop :=
  (∀ i, 1 ≤ (u+w*X i)*(v+w*Y i)) ∧
  (1-(r+l*x)+(t+l*y))*u + (1-(r+l*x)-(t+l*y))*v + c*w ≤ 2*F e (r+l*x) ∧
  0 ≤ 2*(r*x+S e r*grad x y u v) + l*(x^2+(grad x y u v)^2)

private theorem bad_closed {Z : Type} [TopologicalSpace Z] {l u v w : Z → ℝ}
    (hl : Continuous l) (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    IsClosed {s | bad X Y e r t c x y (l s) (u s) (v s) (w s)} := by
  have h1 : IsClosed {s | ∀ i, 1 ≤ (u s+w s*X i)*(v s+w s*Y i)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {s | (1-(r+l s*x)+(t+l s*y))*u s +
      (1-(r+l s*x)-(t+l s*y))*v s + c*w s ≤ 2*F e (r+l s*x)} := by
    unfold F S
    exact isClosed_le (by fun_prop) (by fun_prop)
  have h3 : IsClosed {s | 0 ≤ 2*(r*x+S e r*grad x y (u s) (v s)) +
      l s*(x^2+(grad x y (u s) (v s))^2)} := by
    unfold grad M D
    exact isClosed_le continuous_const (by fun_prop)
  exact h1.inter (h2.inter h3)

private theorem avoid {K : Type} [TopologicalSpace K] [CompactSpace K]
    {p : ℝ → K → Prop} (closed : IsClosed {s : ℝ × K | p s.1 s.2})
    (h : ∀ k, ¬ p 0 k) : ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ k, ¬ p l k := by
  have hC := isClosedMap_fst_of_compactSpace _ closed
  have hn : (0 : ℝ) ∈ (Prod.fst '' {s : ℝ × K | p s.1 s.2})ᶜ := by
    rintro ⟨⟨l,k⟩,hp,hl⟩
    change l = 0 at hl
    subst l
    exact h k hp
  have hav : ∀ᶠ l : ℝ in 𝓝[>] 0, l ∈ (Prod.fst '' {s : ℝ × K | p s.1 s.2})ᶜ :=
    mem_nhdsWithin_of_mem_nhds (hC.isOpen_compl.mem_nhds hn)
  filter_upwards [hav] with l hl
  exact fun k hk => hl ⟨(l,k),hk,rfl⟩

private abbrev Box (r t c : ℝ) :=
  Set.Icc 0 (4/(1-r+t)) × Set.Icc 0 (4/(1-r-t)) × Set.Icc 0 (2/c)

private theorem avoid_bad
    (dir : ∀ u v w, Dual X Y (1-r+t) (1-r-t) c (F e r) u v w → Dir e r t x y u v) :
    ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ k : Box r t c,
      ¬ bad X Y e r t c x y l k.1 k.2.1 k.2.2 := by
  apply avoid
  · exact bad_closed (l := fun s : ℝ × Box r t c => s.1)
      (u := fun s => (s.2.1 : ℝ)) (v := fun s => (s.2.2.1 : ℝ)) (w := fun s => (s.2.2.2 : ℝ))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · intro k h
    obtain ⟨hprod,hbd,hbad⟩ := h
    simp only [zero_mul,add_zero] at hbd hbad
    obtain ⟨q,hq,hg⟩ := dir k.1 k.2.1 k.2.2
      ⟨k.1.property.1,k.2.1.property.1,k.2.2.property.1,hprod,hbd⟩
    have hs : 0 ≤ S e r := sqrt_nonneg _
    unfold grad at hbad
    linarith only [hq,hbad,mul_le_mul_of_nonneg_left hg.le hs]

private theorem near (z : Zone e r t) (x y : ℝ) :
    ∀ᶠ l : ℝ in 𝓝[>] 0, (1-r+t)/2 < 1-(r+l*x)+(t+l*y) ∧
      (1-r-t)/2 < 1-(r+l*x)-(t+l*y) ∧ F e (r+l*x) < 1 := by
  have h1 : IsOpen {l : ℝ | (1-r+t)/2 < 1-(r+l*x)+(t+l*y)} :=
    isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {l : ℝ | (1-r-t)/2 < 1-(r+l*x)-(t+l*y)} :=
    isOpen_lt continuous_const (by fun_prop)
  have h3 : IsOpen {l : ℝ | F e (r+l*x) < 1} := by
    unfold F S
    exact isOpen_lt (by fun_prop) continuous_const
  apply mem_nhdsWithin_of_mem_nhds
  apply (h1.inter (h2.inter h3)).mem_nhds
  have ha : 0 < 1-r+t := z.a0
  have hb : 0 < 1-r-t := z.b0
  simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,zero_mul,add_zero,F,S]
  exact ⟨by linarith only [ha],by linarith only [hb],
    by linarith only [z.lo,z.r0,sqrt_nonneg (e^2-r^2)]⟩

private theorem bounds {a b a' b' f u v w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < c)
    (ha' : a/2 < a') (hb' : b/2 < b') (hf : f < 1) (d : Dual X Y a' b' c f u v w) :
    u ≤ 4/a ∧ v ≤ 4/b ∧ w ≤ 2/c := by
  have hu := mul_nonneg (show 0 ≤ a' by linarith only [ha,ha']) d.hu
  have hv := mul_nonneg (show 0 ≤ b' by linarith only [hb,hb']) d.hv
  have hw := mul_nonneg hp.le d.hz
  refine ⟨(le_div_iff₀ ha).mpr ?_,(le_div_iff₀ hb).mpr ?_,(le_div_iff₀ hp).mpr ?_⟩
  · linarith only [d.bd,hf,hv,hw,mul_le_mul_of_nonneg_right ha'.le d.hu]
  · linarith only [d.bd,hf,hu,hw,mul_le_mul_of_nonneg_right hb'.le d.hv]
  · linarith only [d.bd,hf,hu,hv]

/-- Relative to a feasible centre, a new dual certificate would need
the circle to lie on or below its proposed linear displacement. -/
private theorem obstruction [Fintype J] {l u v w : ℝ} (z : Zone e r t) (hc : Costs X Y) (hp : 0 < c)
    (pr : Primal X Y (1-r+t) (1-r-t) c (F e r)) (hl : 0 < l)
    (d : Dual X Y (1-(r+l*x)+(t+l*y)) (1-(r+l*x)-(t+l*y)) c (F e (r+l*x)) u v w) :
    bad X Y e r t c x y l u v w := by
  have base : 2*F e r ≤ (1-r+t)*u + (1-r-t)*v + c*w := by
    by_contra! h
    have d₀ : Dual X Y (1-r+t) (1-r-t) c (F e r) u v w :=
      ⟨d.hu,d.hv,d.hz,d.prod,h.le⟩
    exact h.ne (dual_tight hc z.a0 z.b0 hp z.gap pr d₀).1
  refine ⟨d.prod,d.bd,?_⟩
  by_contra! h
  have lower : S e r + l*grad x y u v < S e (r+l*x) := by
    apply Real.lt_sqrt_of_sq_lt
    linarith only [z.circle,mul_neg_of_pos_of_neg hl h]
  have upper := d.bd
  unfold F at upper base
  unfold grad M D at lower
  linarith only [base,upper,lower]

end Improvement

/-- A strict direction at every supporting dual certificate gives strictly
better primal rows for all sufficiently small positive steps. -/
theorem improve [Fintype J] (z : Zone e r t) (hc : Costs X Y) (hp : 0 < c)
    (pr : Primal X Y (1-r+t) (1-r-t) c (F e r))
    (dir : ∀ u v z', Dual X Y (1-r+t) (1-r-t) c (F e r) u v z' → Dir e r t x y u v) :
    ∀ᶠ l : ℝ in 𝓝[>] 0,
      Better X Y (1-(r+l*x)+(t+l*y)) (1-(r+l*x)-(t+l*y)) c (F e (r+l*x)) := by
  filter_upwards [show ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l from self_mem_nhdsWithin,
    Improvement.near z x y, Improvement.avoid_bad dir] with l hl hnear hgood
  obtain ⟨ha,hb,hf⟩ := hnear
  by_contra hn
  obtain ⟨u,v,w,d⟩ := separator hc ((half_pos z.a0).trans ha) ((half_pos z.b0).trans hb) hp hn
  obtain ⟨hu,hv,hw⟩ := Improvement.bounds z.a0 z.b0 hp ha hb hf d
  exact hgood (⟨u,d.hu,hu⟩,⟨v,d.hv,hv⟩,⟨w,d.hz,hw⟩)
    (Improvement.obstruction z hc hp pr hl d)

end Iarn4.Sharp
end

/-! ## 15 · Any -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Iarn4.Sharp
open Real Filter Topology
namespace Game
open Binary (Zone S F M D Dir dir_of_slope zone_step upper_end)
variable {I J : Type} [Fintype I] [Fintype J]
variable {X Y : I → J → ℝ} {l : I → ℝ} {e r t g : ℝ}

theorem estimate (h : Minimum e r t g X Y l) (hg : 0 < g)
    (cost : ∀ i, Costs (X i) (Y i)) (hl : ∀ i, 0 ≤ l i)
    (pairs : ∀ i j, ∃ R T, Zone e R T ∧
      Primal (X i) (Y i) (1-R+T) (1-R-T) (l i) (F e R) ∧
      Primal (X j) (Y j) (1-R+T) (1-R-T) (l j) (F e R)) : Estimate e g := by
  classical
  have w := h.1.1
  have hp (i : I) := add_pos_of_nonneg_of_pos (hl i) hg
  let bad := fun i => ¬ Better (X i) (Y i) (1-r+t) (1-r-t) (l i+g) (F e r)
  let K := {i : I // bad i}
  have ex (i : K) := separator (cost i.val) w.a0 w.b0 (hp i.val) i.property
  choose u v z d using ex
  have prop (i : K) := properties w (cost _) (hp _) (d i)
  have sat (i : K) := dual_tight (cost _) w.a0 w.b0 (hp _) w.gap (h.1.2.2 _) (d i)
  have no_dir (x y : ℝ) (hin : Inward r t x y) (hx : r=e → x ≤ 0)
      (hd : ∀ i : K, Dir e r t x y (u i) (v i)) : False := by
    have hb : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i,
        Better (X i) (Y i) (1-(r+a*x)+(t+a*y)) (1-(r+a*x)-(t+a*y))
          (l i+g) (F e (r+a*x)) := by
      apply eventually_all.mpr
      intro i
      apply improve w (cost i) (hp i) (h.1.2.2 i)
      intro U V Z du
      have bi : bad i := by
        intro better
        obtain ⟨p,q,hp',hq',ha,hb,cl,cf⟩ := better
        let c' := (Loss (X i) (Y i) p q + (l i+g))/2
        have pr' : Primal (X i) (Y i) (1-r+t) (1-r-t) c' (F e r) :=
          ⟨p,q,hp',hq',ha,hb,by unfold c'; linarith only [cl],cf.le⟩
        have pos : 0 < c' := by
          have hl0 : 0 ≤ Loss (X i) (Y i) p q := Finset.sum_nonneg fun j _ =>
            add_nonneg (mul_nonneg ((cost i).xb j).1 (hp' j)) (mul_nonneg ((cost i).yb j).1 (hq' j))
          unfold c'; linarith only [hl0,hp i]
        have below : c' < l i+g := by unfold c'; linarith only [cl]
        have lz := (properties w (cost i) (hp i) du).2.2.2.1
        have lt : (1-r+t)*U+(1-r-t)*V+c'*Z < 2*F e r := by
          linarith only [du.bd,mul_lt_mul_of_pos_right below lz]
        have du' : Dual (X i) (Y i) (1-r+t) (1-r-t) c' (F e r) U V Z := {du with bd := lt.le}
        exact lt.ne (dual_tight (cost i) w.a0 w.b0 pos w.gap pr' du').1
      obtain ⟨hu,hv,_⟩ := (sat ⟨i,bi⟩).2.2 U V Z du
      rw [hu,hv]
      exact hd _
    obtain ⟨_,hz,hb'⟩ := ((zone_step w hin hx).and hb).exists
    exact noBetter h hg hz hb'
  have hr : 0 < r := by
    rcases w.r0.eq_or_lt with f|f
    · apply False.elim
      apply no_dir 1 0 ⟨fun _ => by norm_num,fun _ => by norm_num⟩
        (fun heq => by linarith only [heq,f,w.lo])
      intro i
      have hs : 0 < S e r := by unfold S; rw [← f]; exact sqrt_pos.mpr (by nlinarith only [w.lo])
      apply dir_of_slope hs
      simpa [← f] using (prop i).1
    exact f
  have hs : 0 < S e r := by
    rcases (show 0 ≤ S e r from sqrt_nonneg _).eq_or_lt with f|f
    · have hin : Inward r t (-1) (-(t/r)) := by
        constructor
        · intro ht; rw [ht,div_self hr.ne']
        · intro ht; rw [show t = -r by linarith only [ht],neg_div,div_self hr.ne']; norm_num
      exact (no_dir (-1) (-(t/r)) hin (fun _ => by norm_num)
        (fun k => upper_end w f.symm _ _ _)).elim
    exact f
  obtain ⟨i,hi⟩ : ∃ i, bad i := by
    by_contra! hn
    exact noBetter h hg w fun i => not_not.mp (hn i)
  refine middle (Y:=K) w.lo w.hi hr w.left w.right hs w.circle hg (prop ⟨i,hi⟩).2.2.2.2
    (fun i => M (u i) (v i)) (fun i => D (u i) (v i)) (fun i => z i/2) ?_ ?_ ?_
  · intro j
    obtain ⟨hm,hm',hl',hz,_⟩ := prop j
    refine ⟨hm.le,hm',hl',half_pos hz,?_⟩
    have ht := (sat j).2.1
    unfold M D
    unfold F Binary.A Binary.B at ht
    linarith only [ht]
  · intro j k
    obtain ⟨R,T,hz,pj,pk⟩ := pairs j.val k.val
    exact ⟨R,T,S e R,hz.left,hz.circle,transfer (cost _) (d j) pj,transfer (cost _) (d k) pk⟩
  · rintro ⟨x,y,hin,hxy⟩
    exact no_dir x y hin (fun f => by
      have circ := w.circle
      rw [f] at circ hs
      linarith only [circ,sq_pos_of_pos hs]) (fun k => dir_of_slope hs (hxy k))

end Game

end Iarn4.Sharp
end

/-! ## 16 · Scores -/

/-!
# From a bound on the minimum excess loss to a bound on scores

Normalise each input's scores separately within each setting. The same
subtracted constants apply to target and competitor because each law has
mass one. The two factors of one half are the loss scale and the fair prior.
-/

set_option autoImplicit false
noncomputable section
namespace Iarn4.Sharp
namespace Game
variable {I J : Type} [Fintype I] [Fintype J]
variable {e cap : ℝ} {P Q : I → J → ℝ}

omit [Fintype I] in
private theorem row_laws (h : Two e P Q) (i : I) :
    (∀ j, 0 ≤ P i j) ∧ (∀ j, 0 ≤ Q i j) ∧ (∑ j, P i j) = 1 ∧ (∑ j, Q i j) = 1 := by
  obtain ⟨_,_,_,_,hf⟩ := necessary_all (h i i)
  obtain ⟨hp,hq,sp,sq,_⟩ := hf true
  exact ⟨hp,hq,sp,sq⟩

private theorem scale [Nonempty J] {S : J → ℝ} (hs : ∀ j, |S j| ≤ 1) :
    ∃ s : ℝ, (∀ j, 0 ≤ (s-S j)/2 ∧ (s-S j)/2 ≤ 1) ∧ ∃ j, (s-S j)/2 = 0 := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ S Finset.univ_nonempty
  refine ⟨S k,fun j => ⟨?_,?_⟩,k,by ring⟩
  · exact div_nonneg (sub_nonneg.mpr (hk j (Finset.mem_univ j))) (by norm_num)
  · linarith only [(abs_le.mp (hs k)).2,(abs_le.mp (hs j)).1]

private theorem normalise {S T : J → ℝ} (hs : ∀ j, |S j| ≤ 1) (ht : ∀ j, |T j| ≤ 1)
    {P : J → ℝ} (hp : ∑ j, P j = 1) :
    ∃ s t : ℝ, Costs (fun j => (s-S j)/2) (fun j => (t-T j)/2) := by
  rcases isEmpty_or_nonempty J with h | h
  · simp at hp
  obtain ⟨s,hs1,hs0⟩ := scale hs
  obtain ⟨t,ht1,ht0⟩ := scale ht
  exact ⟨s,t,hs1,ht1,hs0,ht0⟩

private theorem score_identity (s t : ℝ) (S T : J → ℝ) {P Q : J → ℝ}
    (hp : ∑ j, P j = 1) (hq : ∑ j, Q j = 1) :
    Loss (fun j => (s-S j)/2) (fun j => (t-T j)/2) P Q =
      (s+t)/2 - (∑ j, (S j*P j + T j*Q j))/2 := by
  calc
    _ = ∑ j, (s*P j+t*Q j-(S j*P j+T j*Q j))/2 := by
      unfold Loss
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,
        ← Finset.mul_sum,← Finset.mul_sum,hp,hq]
      ring

private theorem level_bound (he : 0 < e) (he' : e < ec) (hc : 0 ≤ cap)
    (est : ∀ g, 0 < g → Estimate e g → g ≤ cap)
    (h : Two e P Q) {d : ℝ} (hd : d ∈ Levels e P Q) : d ≤ cap := by
  classical
  obtain ⟨w,S,T,⟨hw,hw1,hs,ht⟩,hd⟩ := hd
  choose s t hcost using fun i => normalise (hs i) (ht i) (row_laws h i).2.2.1
  let X := fun i j => (s i-S i j)/2
  let Y := fun i j => (t i-T i j)/2
  let l := fun i => Loss (X i) (Y i) (P i) (Q i)
  have cost (i : I) : Costs (X i) (Y i) := hcost i
  have hl (i : I) : 0 ≤ l i := by
    obtain ⟨hp,hq,_⟩ := row_laws h i
    exact Finset.sum_nonneg fun j _ => add_nonneg
      (mul_nonneg ((cost i).xb j).1 (hp j)) (mul_nonneg ((cost i).yb j).1 (hq j))
  have small : e < 1/2 := he'.trans ec_lt
  obtain ⟨r,t₀,g,hmin⟩ := opt he small cost hl
  have hg : g ≤ cap := by
    rcases hmin.1.2.1.eq_or_lt with hz | hp
    · exact hz.ge.trans hc
    apply est g hp
    apply estimate hmin hp cost hl
    intro i j
    obtain ⟨R,T',ht',hr',hf⟩ := necessary_all (h i j)
    exact ⟨R,T',⟨he,small,ht',hr'⟩,primary (cost i) (hf true),primary (cost j) (hf false)⟩
  choose U V hf hle using fun i => readout hmin.1.1 (cost i) (hmin.1.2.2 i)
  have phys : Physical e U V :=
    sufficient he.le he'.le ⟨r,t₀,hmin.1.1.left,hmin.1.1.right,hf⟩
  refine (hd U V phys).trans (le_trans ?_ hg)
  unfold Pay
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, w i * g := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      obtain ⟨_,_,sp,sq⟩ := row_laws h i
      obtain ⟨_,_,su,sv,_⟩ := hf i
      have htarget := score_identity (s i) (t i) (S i) (T i) sp sq
      have hcomp := score_identity (s i) (t i) (S i) (T i) su sv
      have hrow : Loss (X i) (Y i) (U i) (V i) ≤ Loss (X i) (Y i) (P i) (Q i)+g := hle i
      unfold X Y at hrow
      rw [htarget,hcomp] at hrow
      linarith only [hrow]
    _ = g := by rw [← Finset.sum_mul,hw1,one_mul]

end Game

/-- A uniform bound on positive estimates controls the supremum over
all finite games, including games with no positive advantage. -/
theorem general_bound {e cap : ℝ} (he : 0 < e) (he' : e < ec) (hc : 0 ≤ cap)
    (est : ∀ g, 0 < g → Estimate e g → g ≤ cap) (n : ℕ) : G n e ≤ cap := by
  rcases (Achievable e n).eq_empty_or_nonempty with h | h
  · rwa [G,h,Real.sSup_empty]
  apply csSup_le h
  rintro d ⟨I,inst,P,Q,ht,hd⟩
  exact Game.level_bound he he' hc est ht hd

end Iarn4.Sharp
end

/-! ## 17 · Pad -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Iarn4.Sharp
open Real
namespace Padding
variable {n : ℕ} {e r t : ℝ}

def label (j : Fin n) : Fin 3 := if h : j.val < 3 then ⟨j.val,h⟩ else 0
def pad (f : Fin 3 → ℝ) (j : Fin n) := if j.val < 3 then f (label j) else 0
def merge (f : Fin n → ℝ) (i : Fin 3) := ∑ j, if label j = i then f j else 0

theorem sum_pad (hn : 3 ≤ n) (f : Fin 3 → ℝ) :
    ∑ j : Fin n, pad f j = ∑ i, f i := by
  symm
  apply Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn)
  · intro j hj
    have h : ¬ j.val < 3 := fun h => hj ⟨⟨j.val,h⟩,Fin.ext rfl⟩
    simp [pad,h]
  · intro i
    simp [pad,label,i.isLt]

theorem pad_fit (hn : 3 ≤ n) {P Q : Fin 3 → ℝ} (hf : Fit e r t P Q) :
    Fit e r t (pad P : Fin n → ℝ) (pad Q) := by
  obtain ⟨hP,hQ,hP1,hQ1,p,q,hp,hq,sp,sq,ha⟩ := hf
  refine ⟨?_,?_,(sum_pad hn P).trans hP1,(sum_pad hn Q).trans hQ1,
    pad p,pad q,?_,?_,(sum_pad hn p).trans sp,(sum_pad hn q).trans sq,?_⟩
  · intro j
    unfold pad
    split
    · exact hP _
    · exact le_rfl
  · intro j
    unfold pad
    split
    · exact hQ _
    · exact le_rfl
  · intro j
    unfold pad
    split
    · exact hp _
    · exact ⟨le_rfl,le_rfl⟩
  · intro j
    unfold pad
    split
    · exact hq _
    · exact ⟨le_rfl,le_rfl⟩
  · apply ha.trans_eq
    rw [← sum_pad hn (fun i => √(p i*q i))]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j.val < 3 <;> simp [pad,h]

theorem merge_pad (hn : 3 ≤ n) (f : Fin 3 → ℝ) :
    merge (pad f : Fin n → ℝ) = f := by
  ext i
  have h := sum_pad hn (fun j => if j = i then f j else 0)
  rw [Finset.sum_ite_eq' _ i, ite_eq_left (Finset.mem_univ _)] at h
  apply Eq.trans _ h
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val < 3 <;> simp [pad,h]

theorem merge_sum (f : Fin n → ℝ) : ∑ i, merge f i = ∑ j, f j := by
  unfold merge
  rw [Finset.sum_comm]
  simp

theorem merge_mono {f g : Fin n → ℝ} (h : ∀ j, f j ≤ g j) (i : Fin 3) :
    merge f i ≤ merge g i := by
  apply Finset.sum_le_sum
  intro j _
  split
  · exact h _
  · exact le_rfl

theorem merge_nonneg {f : Fin n → ℝ} (h : ∀ j, 0 ≤ f j) (i : Fin 3) :
    0 ≤ merge f i := by
  apply Finset.sum_nonneg
  intro j _
  split
  · exact h _
  · exact le_rfl

theorem merge_fit {P Q : Fin n → ℝ} (hf : Fit e r t P Q) :
    Fit e r t (merge P) (merge Q) := by
  obtain ⟨hP,hQ,hP1,hQ1,p,q,hp,hq,sp,sq,ha⟩ := hf
  refine ⟨merge_nonneg hP,merge_nonneg hQ,(merge_sum _).trans hP1,(merge_sum _).trans hQ1,
    merge p,merge q,
    fun i => ⟨merge_nonneg (fun j => (hp j).1) i,merge_mono (fun j => (hp j).2) i⟩,
    fun i => ⟨merge_nonneg (fun j => (hq j).1) i,merge_mono (fun j => (hq j).2) i⟩,
    (merge_sum _).trans sp,(merge_sum _).trans sq,?_⟩
  apply ha.trans
  rw [← merge_sum (fun j => √(p j*q j))]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans _ (Light.sum_sqrt_product (fun j => if label j = i then p j else 0)
    (fun j => if label j = i then q j else 0)
    (fun j => by split; exact (hp j).1; exact le_rfl)
    (fun j => by split; exact (hq j).1; exact le_rfl))
  apply Finset.sum_le_sum
  intro j _
  by_cases h : label j = i <;> simp [h]

theorem score (f : Fin n → ℝ) (x : Fin 3 → ℝ) :
    ∑ j, x (label j)*f j = ∑ i, x i*merge f i := by
  unfold merge
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp [mul_ite]

variable {Y : Type} [Fintype Y]
theorem payoff (w : Y → ℝ) (S T : Y → Fin 3 → ℝ) (P Q : Y → Fin n → ℝ) :
    Pay w (fun i j => S i (label j)) (fun i j => T i (label j)) P Q =
      Pay w S T (fun i => merge (P i)) (fun i => merge (Q i)) := by
  unfold Pay
  simp only [Finset.sum_add_distrib, score]

theorem achievable (he : 0 < e) (hc : e < ec) (hn : 3 ≤ n) :
    Achievable e 3 ⊆ Achievable e n := by
  rintro z ⟨Y,fy,P,Q,ht,w,S,T,⟨hw,h1,hs,ht'⟩,hgap⟩
  refine ⟨Y,fy,fun i => pad (P i),fun i => pad (Q i),?_,w,
    fun i j => S i (label j),fun i j => T i (label j),
    ⟨hw,h1,fun i j => hs i _,fun i j => ht' i _⟩,?_⟩
  · intro i j
    obtain ⟨r,t,htr,hre,hfit⟩ := necessary_all (ht i j)
    exact sufficient he.le hc.le ⟨r,t,htr,hre,fun b => pad_fit hn (hfit b)⟩
  · intro U V h
    obtain ⟨r,t,htr,hre,hfit⟩ := necessary_all h
    rw [payoff,payoff]
    simp only [merge_pad hn]
    exact hgap _ _ (sufficient he.le hc.le ⟨r,t,htr,hre,fun i => merge_fit (hfit i)⟩)

end Padding

theorem pad_three {e : ℝ} {n : ℕ} (he : 0 < e) (hc : e < ec) (hn : 3 ≤ n)
    (hp : 0 < G 3 e) : G 3 e ≤ G n e := by
  have hne : (Achievable e 3).Nonempty := by
    by_contra h
    rw [G,Set.not_nonempty_iff_eq_empty.mp h,Real.sSup_empty] at hp
    exact (lt_irrefl _) hp
  exact csSup_le_csSup (achievable_bounded _ _) hne (Padding.achievable he hc hn)

end Iarn4.Sharp
end

/-! ## 18 · RowDefs -/

set_option autoImplicit false
noncomputable section
namespace Iarn4.Sharp
open Real Filter Topology
open Iarn4.Binary (S F M D W)

structure Row (n : ℕ) (e R T g m d D : ℝ) where
  P : Fin n → ℝ
  Q : Fin n → ℝ
  X : Fin n → ℝ
  Y : Fin n → ℝ
  xb : ∀ j, |X j| ≤ 1
  yb : ∀ j, |Y j| ≤ 1
  gap : ∀ (r t : ℝ) (U V : Fin n → ℝ), |t| ≤ r → r ≤ e → Fit e r t U V →
    D*g+(m-1)*(r-R)+d*(t-T)+S e R-S e r ≤
      D*((∑ j, (X j*P j+Y j*Q j))/2-(∑ j, (X j*U j+Y j*V j))/2)

structure RowData (n b : ℕ) (c : ℝ) (e R T u v K : ℝ → ℝ) (U V T₀ : ℝ) : Prop where
  dim : n = 2 ∨ n = 3
  hb : 0 < b
  hc : 0 < c
  hu : 0 < U
  hv : 0 < V
  ht : |T₀| < ec/√2
  el : Tendsto e (𝓝[>] 0) (𝓝 ec)
  rl : Tendsto R (𝓝[>] 0) (𝓝 (ec/√2))
  tl : Tendsto T (𝓝[>] 0) (𝓝 T₀)
  ul : Tendsto (fun k => u k/k) (𝓝[>] 0) (𝓝 U)
  vl : Tendsto (fun k => v k/k) (𝓝[>] 0) (𝓝 V)
  kl : Tendsto K (𝓝[>] 0) (𝓝 0)
  eq : ∀ᶠ k in 𝓝[>] 0, 0 ≤ K k ∧ (K k = 0 ∨ n = 3) ∧
    (1-R k+T k-K k)*u k + (1-R k-T k-K k)*v k = (F (e k) (R k)-K k)*(1+u k*v k)

def Offset (b : ℕ) (c : ℝ) (e R u v : ℝ → ℝ) (U V x : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ Y Z : ℝ, Tendsto y (𝓝[>] 0) (𝓝 Y) ∧
    Tendsto (fun k => ((1-R k/S (e k) (R k)-M (u k) (v k))*x -
      D (u k) (v k)*y k)/k^b) (𝓝[>] 0) (𝓝 Z) ∧ B*x^2/2 + c/(2*min U V) < Z

end Iarn4.Sharp
end

/-! ## 19 · RowCalc -/

/-! Lower bounds on the two square roots and exact curvature of the
circle. No differentiability assumption is needed at a zero small entry. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Iarn4.Sharp.RowAux
open Real Filter Topology
open Iarn4.Binary (S F)

theorem root_bound {a q u : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (hu : 0 < u) :
    a*u+q/u - u*(a-q/u^2)^2/a ≤ 2*√(a*q) := by
  let E := a*u + q/u
  let H := 2*√(a*q)
  have h : a*u ≤ E+H := le_trans (le_add_of_nonneg_right (div_nonneg hq hu.le))
    (le_add_of_nonneg_right (by unfold H; positivity))
  have eq : (E-H)*(E+H) = (u*(a-q/u^2))^2 := by
    rw [mul_comm,← sq_sub_sq,show H^2 = 4*(a*q) by
      unfold H; rw [mul_pow,Real.sq_sqrt (mul_nonneg ha.le hq)]; ring]
    unfold E
    field_simp
    ring
  have hh : (E-H)*(a*u) ≤ (u*(a-q/u^2))^2 := by
    rcases le_total H E with h'|h'
    · rw [← eq]
      exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h')
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h')
        (mul_pos ha hu).le) (sq_nonneg _)
  have aux : E-H ≤ u*(a-q/u^2)^2/a := by
    apply (mul_le_mul_iff_left₀ hu).mp
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith only [hh]
  exact sub_le_comm.mp aux

def bend (e R ρ : ℝ) :=
  (1+((2*R+ρ)/(S e (R+ρ)+S e R))^2)/(2*S e R)

theorem circle_eq {e R ρ : ℝ} (hs : 0 < S e R) (hn : 0 < S e (R+ρ)) :
    F e (R+ρ) = F e R - (1-R/S e R)*ρ + bend e R ρ * ρ^2 := by
  have eq (r : ℝ) (h : 0 < S e r) : (S e r)^2 = e^2-r^2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp h).le
  have h := eq R hs
  have h' := eq (R+ρ) hn
  have ed : S e R-S e (R+ρ) = ((2*R+ρ)/(S e (R+ρ)+S e R))*ρ := by
    rw [div_mul_eq_mul_div,eq_div_iff (add_pos hn hs).ne']
    linarith only [h,h']
  unfold F bend
  rw [show ∀ x : ℝ, (1+x^2)/(2*S e R)*ρ^2 = (ρ^2+(x*ρ)^2)/(2*S e R)
    from fun x => by ring, ← ed]
  field_simp
  linarith only [h,h']

end Iarn4.Sharp.RowAux
end

/-! ## 20 · RowModel -/

/-! A row on two or three outcomes. Retained laws at a displaced point
witness Fit. At the contact point the dual endpoint gives a game. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Iarn4.Sharp.RowAux
open Real
open Iarn4.Binary (A F S M D W L)
local notation "A'" => Iarn4.Binary.B

def vec (n : ℕ) (a b c : ℝ) (i : Fin n) :=
  if i.val = 0 then a else if i.val = 1 then b else c

def lawP (n : ℕ) (p K : ℝ) := vec n (1-K-p) p K
def lawQ (n : ℕ) (q K : ℝ) := vec n q (1-K-q) K

variable {n : ℕ} {e R T r t g u v K p q : ℝ}

structure At (e r t K p q : ℝ) : Prop where
  zone : |t| ≤ r
  hp : 0 ≤ p
  hq : 0 ≤ q
  ha : 0 ≤ A r t-K-p
  hb : 0 ≤ A' r t-K-q
  aff : F e r ≤ √((A r t-K-p)*q)+√((A' r t-K-q)*p)+K

structure Dim (n : ℕ) (K : ℝ) : Prop where
  size : n = 2 ∨ n = 3
  zero : K = 0 ∨ n = 3
  pos : 0 ≤ K

private theorem total (d : Dim n K) (a b : ℝ) : ∑ i, vec n a b K i = a+b+K := by
  rcases d.size with rfl|rfl
  · have hk := d.zero.resolve_right (by decide)
    rw [Fin.sum_univ_two,hk,add_zero]
    rfl
  · rw [Fin.sum_univ_three]
    rfl

theorem fit (d : Dim n K) (h : At e r t K p q) :
    Fit e r t (lawP n p K) (lawQ n q K) := by
  have ha := h.ha
  have hb := h.hb
  have hz := abs_le.mp h.zone
  unfold A at ha
  unfold Iarn4.Binary.B at hb
  refine ⟨?_,?_,?_,?_,vec n (A r t-K-p) p K,vec n q (A' r t-K-q) K,?_,?_,?_,?_,?_⟩
  · intro i
    unfold lawP vec
    split_ifs <;> linarith only [ha,hz.2,h.hp,d.pos]
  · intro i
    unfold lawQ vec
    split_ifs <;> linarith only [hb,hz.1,h.hq,d.pos]
  · rw [lawP,total d]; ring
  · rw [lawQ,total d]; ring
  · intro i
    unfold lawP vec A
    split_ifs <;> constructor <;> linarith only [ha,hz.2,h.hp,d.pos]
  · intro i
    unfold lawQ vec Iarn4.Binary.B
    split_ifs <;> constructor <;> linarith only [hb,hz.1,h.hq,d.pos]
  · rw [total d,A]; ring
  · rw [total d,Iarn4.Binary.B]; ring
  · have aux : ∀ i : Fin n,
        √(vec n (A r t-K-p) p K i * vec n q (A' r t-K-q) K i) =
        vec n (√((A r t-K-p)*q)) (√((A' r t-K-q)*p)) K i := by
      intro i
      unfold vec
      split_ifs
      · rfl
      · rw [mul_comm]
      · rw [← sq,Real.sqrt_sq d.pos]
    simp_rw [aux]
    rw [total d]
    exact h.aff

private theorem weighted (d : Dim n K) (u v p q : ℝ) :
    (∑ i, (lawP n p K i*vec n u (1/v) 1 i + lawQ n q K i/vec n u (1/v) 1 i)) =
      (1-K-p)*u+q/u+(p/v+(1-K-q)*v)+2*K := by
  have eq : (1-K-q)/(1/v) = (1-K-q)*v := by simp [div_eq_mul_inv]
  rcases d.size with rfl|rfl
  · have hk := d.zero.resolve_right (by decide)
    rw [Fin.sum_univ_two]
    change (1-K-p)*u+q/u+(p*(1/v)+(1-K-q)/(1/v)) = _
    rw [eq,hk]; ring
  · rw [Fin.sum_univ_three]
    change (1-K-p)*u+q/u+(p*(1/v)+(1-K-q)/(1/v))+(K*1+K/1) = _
    rw [eq]; ring

private def score (D u z : ℝ) := 1-(z-u)/D

private theorem score_bound {D u z : ℝ} (hd : 0 < D) (lo : u ≤ z) (hi : z-u ≤ 2*D) :
    |score D u z| ≤ 1 := by
  have h₁ := div_nonneg (sub_nonneg.mpr lo) hd.le
  have h₂ := (div_le_iff₀ hd).mpr hi
  unfold score
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem score_eq {D : ℝ} (hd : 0 < D) (u v : ℝ) (P Q z : Fin n → ℝ)
    (p1 : ∑ i, P i = 1) (q1 : ∑ i, Q i = 1) :
    D*(∑ i, (score D u (z i)*P i + score D v (1/z i)*Q i)) +
      ∑ i, (P i*z i+Q i/z i) = 2*D+u+v := by
  calc
    _ = (D+u)*(∑ i, P i)+(D+v)*(∑ i, Q i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold score
      simp only [div_eq_mul_inv]
      have eq := mul_inv_cancel₀ hd.ne'
      linear_combination (P i*(u-z i)+Q i*(v-(z i)⁻¹))*eq
    _ = _ := by rw [p1,q1]; ring

structure Paid (e R T g u v K p q : ℝ) : Prop where
  hu : 0 < u
  hv : 0 < v
  u1 : u < 1
  v1 : v < 1
  eq : (1-K-p)*u+q/u+(p/v+(1-K-q)*v)+2*K + g*W u v =
    2*F e R+(R-T)*u+(R+T)*v

theorem assemble {r₁ t₁ r₂ t₂ : ℝ} (d : Dim n K) (h : Paid e R T g u v K p q)
    (a : At e r₁ t₁ K p q) (b : At e r₂ t₂ K p q) :
    ∃ row : Row n e R T g (M u v) (D u v) (W u v/2),
      Fit e r₁ t₁ row.P row.Q ∧ Fit e r₂ t₂ row.P row.Q := by
  let z := vec n u (1/v) 1
  have hu := h.hu
  have hv := h.hv
  have huv : u*v < 1 := (mul_lt_of_lt_one_right hu h.v1).trans h.u1
  have hd : 0 < W u v/2 := half_pos (Binary.Wpos hv huv)
  have hz (i : Fin n) : 0 < z i ∧ u ≤ z i ∧ v*z i ≤ 1 := by
    unfold z vec
    split_ifs
    · exact ⟨hu,le_rfl,by rw [mul_comm]; exact huv.le⟩
    · exact ⟨one_div_pos.mpr hv,(le_div_iff₀ hv).mpr huv.le,(mul_div_cancel₀ _ hv.ne').le⟩
    · exact ⟨one_pos,h.u1.le,by rw [mul_one]; exact h.v1.le⟩
  have fa := fit d a
  refine ⟨⟨lawP n p K, lawQ n q K,fun i => score (W u v/2) u (z i),
    fun i => score (W u v/2) v (1/z i),?_,?_,?_⟩,fa,fit d b⟩
  · intro i
    apply score_bound hd (hz i).2.1
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have hl : z i ≤ 1/v := (le_div_iff₀ hv).mpr (by rw [mul_comm]; exact (hz i).2.2)
    exact le_trans (show z i-u ≤ L u v by unfold L; linarith only [hl])
      (le_max_left (L u v) (L v u))
  · intro i
    apply score_bound hd ((le_div_iff₀ (hz i).1).mpr (hz i).2.2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have hl := one_div_le_one_div_of_le hu (hz i).2.1
    exact le_trans (show 1/z i-v ≤ L v u by unfold L; linarith only [hl])
      (le_max_right (L u v) (L v u))
  · intro r t U V _ _ hfit
    obtain ⟨_,_,hU,hV,p',q',hP,hQ,mP,mQ,aff⟩ := hfit
    have ep := ReadoutBridge.endpoint hU hV hP hQ mP mQ aff hz
    have actual := score_eq hd u v _ _ z fa.2.2.1 fa.2.2.2.1
    have alt := score_eq hd u v U V z hU hV
    unfold z at actual
    rw [weighted d] at actual
    have hh := h.eq
    unfold M D
    unfold F at hh
    change 2*(1-e-r-S e r)+_+_ ≤ _ at ep
    unfold z at ep alt ⊢
    linarith only [actual,alt,ep,hh]

end Iarn4.Sharp.RowAux
end

/-! ## 21 · RowSide -/

/-! Normalize the small probabilities by k² before taking limits. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Iarn4.Sharp.RowAux
open Real Filter Topology
open Iarn4.Binary (A F S M D W L)
local notation "A'" => Iarn4.Binary.B
local notation "ℱ" => 𝓝[>] (0 : ℝ)

theorem k_pos : ∀ᶠ k : ℝ in ℱ, 0 < k := self_mem_nhdsWithin
theorem k_lim : Tendsto (fun k : ℝ => k) ℱ (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem pow_lim {i : ℕ} (hi : 0 < i) : Tendsto (fun k : ℝ => k^i) ℱ (𝓝 0) := by
  simpa only [zero_pow hi.ne'] using k_lim.pow i

theorem small_lim {u : ℝ → ℝ} {U : ℝ} (hu : Tendsto (fun k => u k/k) ℱ (𝓝 U)) :
    Tendsto u ℱ (𝓝 0) := by
  have ht := hu.mul k_lim
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [k_pos] with k hk
  exact div_mul_cancel₀ _ hk.ne'

theorem small_pos {u : ℝ → ℝ} {U : ℝ} (hu : Tendsto (fun k => u k/k) ℱ (𝓝 U))
    (hp : 0 < U) : ∀ᶠ k in ℱ, 0 < u k := by
  filter_upwards [k_pos,hu.eventually (lt_mem_nhds hp)] with k hk h
  exact (div_pos_iff_of_pos_right hk).mp h

def dec (i : ℕ) (c k : ℝ) := c*k*(k^i)^2

def err (i : ℕ) (k a α u c d : ℝ) :=
  u*(α+c*k*k^i+d*k^(i-1)/(u/k)^2)^2/(a+k^i*α+dec i c k)

structure Side (i : ℕ) (k a α u c d : ℝ) : Prop where
  large : 0 < a+k^i*α+dec i c k
  small : 0 < u^2*a-dec i d k
  root : (a+k^i*α+dec i c k)*u+(u^2*a-dec i d k)/u-err i k a α u c d*(k^i)^2 ≤
    2*√((a+k^i*α+dec i c k)*(u^2*a-dec i d k))

theorem side_limit {i : ℕ} {u a α : ℝ → ℝ} {U A₀ X : ℝ} (c d : ℝ)
    (hi : 0 < i) (hu : Tendsto (fun k => u k/k) ℱ (𝓝 U)) (hp : 0 < U)
    (ha : Tendsto a ℱ (𝓝 A₀)) (hA : 0 < A₀) (hx : Tendsto α ℱ (𝓝 X)) :
    Tendsto (fun k => err i k (a k) (α k) (u k) c d) ℱ (𝓝 0) ∧
      ∀ᶠ k in ℱ, Side i k (a k) (α k) (u k) c d := by
  have hc : Tendsto (fun _ : ℝ => c) ℱ (𝓝 c) := tendsto_const_nhds
  have hd : Tendsto (fun _ : ℝ => d) ℱ (𝓝 d) := tendsto_const_nhds
  have hs := pow_lim hi
  have h₁ : Tendsto (fun k => a k+k^i*α k+dec i c k) ℱ (𝓝 A₀) := by
    simpa only [zero_mul,mul_zero,add_zero,dec] using
      (ha.add (hs.mul hx)).add ((hc.mul k_lim).mul (hs.pow 2))
  have h₂ : Tendsto (fun k => (u k/k)^2*a k-d*k^(i-1)*k^i) ℱ (𝓝 (U^2*A₀)) := by
    simpa only [mul_zero,sub_zero] using
      ((hu.pow 2).mul ha).sub ((hd.mul (k_lim.pow (i-1))).mul hs)
  constructor
  · have h₃ := (hx.add ((hc.mul k_lim).mul hs)).add
      ((hd.mul (k_lim.pow (i-1))).div (hu.pow 2) (pow_ne_zero _ hp.ne'))
    have lim := ((small_lim hu).mul (h₃.pow 2)).div h₁ hA.ne'
    simp only [zero_mul,zero_div] at lim
    exact lim
  filter_upwards [k_pos,small_pos hu hp,h₁.eventually (lt_mem_nhds hA),
    h₂.eventually (lt_mem_nhds (mul_pos (pow_pos hp 2) hA))] with k hk hup hl ht
  have pow : k^(i-1)*k = k^i := by rw [← pow_succ,Nat.sub_add_cancel hi]
  have pow' : k^(i-1) = k^i/k := (eq_div_iff hk.ne').mpr pow
  have hq : 0 < (u k)^2*a k-dec i d k := by
    have eq : (u k)^2*a k-dec i d k =
        ((u k/k)^2*a k-d*k^(i-1)*k^i)*k^2 := by
      rw [pow',dec]
      field_simp
    rw [eq]
    exact mul_pos ht (pow_pos hk _)
  refine ⟨hl,hq,?_⟩
  have hz : a k+k^i*α k+dec i c k-((u k)^2*a k-dec i d k)/(u k)^2 =
      (α k+c*k*k^i+d*k^(i-1)/(u k/k)^2)*k^i := by
    rw [pow']
    unfold dec
    field_simp
    ring
  have hh := root_bound hl hq.le hup
  rw [hz] at hh
  unfold err
  rw [div_mul_eq_mul_div,mul_assoc (u k) (_^2) (_^2),← mul_pow]
  exact hh

def big (a b u v : ℝ) := (a-v^2*b)/(1-u^2*v^2)

theorem big_lim {a b u v : ℝ → ℝ} {A₀ B₀ : ℝ}
    (ha : Tendsto a ℱ (𝓝 A₀)) (hb : Tendsto b ℱ (𝓝 B₀))
    (hu : Tendsto u ℱ (𝓝 0)) (hv : Tendsto v ℱ (𝓝 0)) :
    Tendsto (fun k => big (a k) (b k) (u k) (v k)) ℱ (𝓝 A₀) := by
  have h₁ : Tendsto (fun _ : ℝ => (1:ℝ)) ℱ (𝓝 1) := tendsto_const_nhds
  have lim := (ha.sub ((hv.pow 2).mul hb)).div
    (h₁.sub ((hu.pow 2).mul (hv.pow 2))) (by norm_num)
  simp at lim
  exact lim

theorem big_eq {a b u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hu' : u < 1) (hv' : v < 1) :
    big a b u v + v^2*big b a v u = a := by
  have h : 0 < 1-u^2*v^2 := by
    rw [← mul_pow]
    have ht := (mul_lt_of_lt_one_right hu hv').trans hu'
    nlinarith only [ht,mul_pos hu hv]
  unfold big
  rw [mul_comm (v^2) (u^2),← mul_div_assoc,← add_div,div_eq_iff h.ne']
  ring

theorem bend_lim {e R ρ : ℝ → ℝ} (he : Tendsto e ℱ (𝓝 ec))
    (hr : Tendsto R ℱ (𝓝 (ec/√2))) (hp : Tendsto ρ ℱ (𝓝 0)) :
    Tendsto (fun k => bend (e k) (R k) (ρ k)) ℱ (𝓝 (B/2)) ∧
    ∀ᶠ k in ℱ, 0 < S (e k) (R k) ∧ 0 < S (e k) (R k+ρ k) := by
  let r := ec/√2
  have rr : 0 < r := div_pos ec_pos (by positivity)
  have eq : √(ec^2-r^2) = r := by
    have h : r^2 = ec^2/2 := by unfold r; rw [div_pow,sqrt2sq]
    rw [show ec^2-r^2=r^2 by linarith,Real.sqrt_sq rr.le]
  have hS (x : ℝ → ℝ) (hx : Tendsto x ℱ (𝓝 r)) : Tendsto (fun k => S (e k) (x k)) ℱ (𝓝 r) := by
    simpa only [eq,S] using ((he.pow 2).sub (hx.pow 2)).sqrt
  have h₁ := hS R hr
  have h₂ := hS (fun k => R k+ρ k) (by simpa using hr.add hp)
  refine ⟨?_,(h₁.eventually (lt_mem_nhds rr)).and (h₂.eventually (lt_mem_nhds rr))⟩
  have ht : Tendsto (fun _ : ℝ => (2:ℝ)) ℱ (𝓝 2) := tendsto_const_nhds
  have ho : Tendsto (fun _ : ℝ => (1:ℝ)) ℱ (𝓝 1) := tendsto_const_nhds
  have hs : Tendsto (fun k => (2*R k+ρ k)/(S (e k) (R k+ρ k)+S (e k) (R k))) ℱ (𝓝 1) := by
    have hl : Tendsto R ℱ (𝓝 r) := hr
    have lim := ((ht.mul hl).add hp).div (h₂.add h₁) (add_pos rr rr).ne'
    simp only [add_zero,← two_mul,div_self (show 2*r ≠ 0 by positivity)] at lim
    exact lim
  have h := (ho.add (hs.pow 2)).div (ht.mul h₁) (show 2*r ≠ 0 by positivity)
  have eq' : (1+(1:ℝ)^2)/(2*r) = B/2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    unfold r B ec
    field_simp
    linarith only [sqrt2sq]
  rw [eq'] at h
  exact h

end Iarn4.Sharp.RowAux
end

/-! ## 22 · RowShift -/

/-! Reconstruct the two retained pairs at contact and bound the
affinity after a displacement in both parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Iarn4.Sharp.RowAux
open Real Filter Topology
open Iarn4.Binary (A F S M D W L)
local notation "A'" => Iarn4.Binary.B

structure Seed (e R T K u v a b : ℝ) : Prop where
  hu : 0 < u
  hv : 0 < v
  u1 : u < 1
  v1 : v < 1
  left : A R T-K = a+v^2*b
  right : A' R T-K = b+u^2*a
  touch : F e R = a*u+b*v+K

variable {i : ℕ} {e R T K u v a b k c x y : ℝ}

theorem seed (hu : 0 < u) (hv : 0 < v) (hu' : u < 1) (hv' : v < 1)
    (h : (1-R+T-K)*u+(1-R-T-K)*v = (F e R-K)*(1+u*v)) :
    Seed e R T K u v (big (A R T-K) (A' R T-K) u v)
      (big (A' R T-K) (A R T-K) v u) := by
  have hl := big_eq (a := A R T-K) (b := A' R T-K) hu hv hu' hv'
  have hr := big_eq (a := A' R T-K) (b := A R T-K) hv hu hv' hu'
  refine ⟨hu,hv,hu',hv',hl.symm,hr.symm,?_⟩
  unfold A Iarn4.Binary.B at *
  apply (mul_right_cancel₀ (show 1+u*v ≠ 0 by positivity))
  linear_combination -h - u*hl - v*hr

/-- The paid amounts C and H are assigned to the two error bins. -/
theorem paid {C H : ℝ} (s : Seed e R T K u v a b)
    (h : C*L u v+H*L v u = c*W u v) :
    Paid e R T (dec i c k) u v K (v^2*b-dec i C k) (u^2*a-dec i H k) := by
  have hu := s.hu
  have hv := s.hv
  refine ⟨hu,hv,s.u1,s.v1,?_⟩
  rw [s.touch]
  have hl := s.left
  have hr := s.right
  unfold A at hl
  unfold Iarn4.Binary.B at hr
  rw [show 1-K-(v^2*b-dec i C k) = a+dec i C k+(R-T) by linarith only [hl],
    show 1-K-(u^2*a-dec i H k) = b+dec i H k+(R+T) by linarith only [hr]]
  unfold dec
  rw [show c*k*(k^i)^2*W u v = (c*W u v)*k*(k^i)^2 by ring,← h]
  unfold L
  field_simp
  ring

def rate (k u v C H : ℝ) := C*(1/(v/k)-k*u)+H*(1/(u/k)-k*v)

def margin (i : ℕ) (k e R u v x y : ℝ) :=
  ((1-R/S e R-M u v)*x-D u v*y)/k^i

private theorem tangent {C H : ℝ} (s : Seed e R T K u v a b)
    (k x y : ℝ) (i : ℕ) :
    (a+k^i*(-x+y)+dec i C k)*u+(u^2*a-dec i H k)/u+
    ((b+k^i*(-x-y)+dec i H k)*v+(v^2*b-dec i C k)/v) =
    2*(a*u+b*v)-2*k^i*(M u v*x+D u v*y)-(k^i)^2*rate k u v C H := by
  have hu := s.hu
  have hv := s.hv
  unfold rate dec M D
  rw [show (1:ℝ)/(v/k)=k/v by simp [div_eq_mul_inv],
      show (1:ℝ)/(u/k)=k/u by simp [div_eq_mul_inv]]
  field_simp
  ring

theorem shift {C H : ℝ} (s : Seed e R T K u v a b) (hk : 0 < k)
    (hs : 0 < S e R) (hn : 0 < S e (R+k^i*x)) (hz : |T+k^i*y| ≤ R+k^i*x)
    (h₁ : Side i k a (-x+y) u C H) (h₂ : Side i k b (-x-y) v H C)
    (h : rate k u v C H+err i k a (-x+y) u C H+err i k b (-x-y) v H C+
      2*bend e R (k^i*x)*x^2 < 2*margin i k e R u v x y) :
    At e (R+k^i*x) (T+k^i*y) K (v^2*b-dec i C k) (u^2*a-dec i H k) := by
  have hl := s.left
  have hr := s.right
  have hA : A (R+k^i*x) (T+k^i*y)-K-(v^2*b-dec i C k) = a+k^i*(-x+y)+dec i C k := by
    unfold A at *
    linarith only [hl]
  have hB : A' (R+k^i*x) (T+k^i*y)-K-(u^2*a-dec i H k) = b+k^i*(-x-y)+dec i H k := by
    unfold Iarn4.Binary.B at *
    linarith only [hr]
  refine ⟨hz,h₂.small.le,h₁.small.le,hA.symm ▸ h₁.large.le,hB.symm ▸ h₂.large.le,?_⟩
  rw [hA,hB,circle_eq hs hn,s.touch]
  have nm := mul_lt_mul_of_pos_right h (show 0 < (k^i)^2 by positivity)
  have eq : 2*margin i k e R u v x y*(k^i)^2 =
      2*((1-R/S e R-M u v)*x-D u v*y)*k^i := by
    unfold margin
    field_simp
  rw [eq] at nm
  linarith only [nm,h₁.root,h₂.root,tangent (C := C) (H := H) s k x y i]

end Iarn4.Sharp.RowAux
end

/-! ## 23 · Row -/

/-! Strict leading margins suffice for the same row at two displacements.
The larger derivative determines which of its two errors is reduced. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Iarn4.Sharp
open Real Filter Topology
open Iarn4.Binary (A F S M D W L)
local notation "A'" => Iarn4.Binary.B
local notation "ℱ" => 𝓝[>] (0 : ℝ)

namespace RowAux

private theorem strict {f g : ℝ → ℝ} {x y : ℝ}
    (hf : Tendsto f ℱ (𝓝 x)) (hg : Tendsto g ℱ (𝓝 y)) (h : x < y) :
    ∀ᶠ k in ℱ, f k < g k := by
  filter_upwards [(hg.sub hf).eventually (lt_mem_nhds (sub_pos.mpr h))] with k hk
  exact sub_pos.mp hk

variable {n b : ℕ} {c : ℝ} {e R T u v K : ℝ → ℝ} {U V T₀ x : ℝ} {y : ℝ → ℝ}

private theorem rate_lim (h : RowData n b c e R T u v K U V T₀) (C H : ℝ) :
    Tendsto (fun k => rate k (u k) (v k) C H) ℱ (𝓝 (C/V+H/U)) := by
  have ho : Tendsto (fun _ : ℝ => (1:ℝ)) ℱ (𝓝 1) := tendsto_const_nhds
  have ht := (((ho.div h.vl h.hv.ne').sub (k_lim.mul (small_lim h.ul))).const_mul C).add
    (((ho.div h.ul h.hu.ne').sub (k_lim.mul (small_lim h.vl))).const_mul H)
  simp only [mul_zero,sub_zero,← mul_div_assoc,mul_one] at ht
  exact ht

theorem row_at (h : RowData n b c e R T u v K U V T₀) (o : Offset b c e R u v U V x y)
    {a d : ℝ → ℝ} {A₀ B₀ : ℝ} (ha : Tendsto a ℱ (𝓝 A₀)) (hd : Tendsto d ℱ (𝓝 B₀))
    (hA : 0 < A₀) (hB : 0 < B₀)
    (C H : ℝ) (cost : C/V+H/U ≤ c/min U V) :
    ∀ᶠ k in ℱ, Seed (e k) (R k) (T k) (K k) (u k) (v k) (a k) (d k) →
      At (e k) (R k+k^b*x) (T k+k^b*y k) (K k)
        ((v k)^2*d k-dec b C k) ((u k)^2*a k-dec b H k) := by
  obtain ⟨Y,Z,hy,hz,hgap⟩ := o
  have hx : Tendsto (fun _ : ℝ => -x) ℱ (𝓝 (-x)) := tendsto_const_nhds
  obtain ⟨hl,hl'⟩ := side_limit C H h.hb h.ul h.hu ha hA (hx.add hy)
  obtain ⟨hr,hr'⟩ := side_limit H C h.hb h.vl h.hv hd hB (hx.sub hy)
  have hp : Tendsto (fun k : ℝ => k^b*x) ℱ (𝓝 0) := by
    simpa only [zero_mul] using (pow_lim h.hb).mul_const x
  have hq : Tendsto (fun k : ℝ => k^b*y k) ℱ (𝓝 0) := by
    simpa only [zero_mul] using (pow_lim h.hb).mul hy
  have hs := h.rl.add hp
  have ht := h.tl.add hq
  rw [add_zero] at hs ht
  have hzone := strict ht.abs hs h.ht
  obtain ⟨hb,hcircle⟩ := bend_lim h.el h.rl hp
  have htotal := (((rate_lim h C H).add hl).add hr).add ((hb.const_mul 2).mul_const (x^2))
  have lt : C/V+H/U+0+0+2*(B/2)*x^2 < 2*Z := by
    rw [show c/(2*min U V) = (c/min U V)/2 by ring] at hgap
    linarith only [hgap,cost]
  filter_upwards [k_pos,hzone,hcircle,hl',hr',strict htotal (hz.const_mul 2) lt]
    with k hk hzn hh h₁ h₂ hm
  intro seed
  exact shift seed hk hh.1 hh.2 hzn.le h₁ h₂ hm

end RowAux
open RowAux

/-- A row with the same active score floor at the contact and actual
physical fits at each of the two requested displacements. -/
theorem row_exists {n b : ℕ} {c : ℝ} {e R T u v K : ℝ → ℝ} {U V T₀ x₁ x₂ : ℝ}
    {y₁ y₂ : ℝ → ℝ} (h : RowData n b c e R T u v K U V T₀)
    (h₁ : Offset b c e R u v U V x₁ y₁) (h₂ : Offset b c e R u v U V x₂ y₂) :
    ∀ᶠ k in 𝓝[>] 0, ∃ row : Row n (e k) (R k) (T k) (c*k*(k^b)^2)
      (M (u k) (v k)) (D (u k) (v k)) (W (u k) (v k)/2),
      Fit (e k) (R k+k^b*x₁) (T k+k^b*y₁ k) row.P row.Q ∧
      Fit (e k) (R k+k^b*x₂) (T k+k^b*y₂ k) row.P row.Q := by
  let a := fun k => A (R k) (T k)-K k
  let d := fun k => A' (R k) (T k)-K k
  let l := fun k => big (a k) (d k) (u k) (v k)
  let r := fun k => big (d k) (a k) (v k) (u k)
  have ho : Tendsto (fun _ : ℝ => (1:ℝ)) ℱ (𝓝 1) := tendsto_const_nhds
  have ha : Tendsto a ℱ (𝓝 (1-ec/√2+T₀)) := by
    simpa only [a,A,sub_zero] using ((ho.sub h.rl).add h.tl).sub h.kl
  have hd : Tendsto d ℱ (𝓝 (1-ec/√2-T₀)) := by
    simpa only [d,Iarn4.Binary.B,sub_zero] using ((ho.sub h.rl).sub h.tl).sub h.kl
  have hu := small_lim h.ul
  have hv := small_lim h.vl
  have hA : 0 < 1-ec/√2+T₀ := by
    linarith only [(abs_lt.mp h.ht).1,div_lt_self ec_pos sqrt2lo,ec_lt]
  have hB : 0 < 1-ec/√2-T₀ := by
    linarith only [(abs_lt.mp h.ht).2,div_lt_self ec_pos sqrt2lo,ec_lt]
  have hl := big_lim ha hd hu hv
  have hr := big_lim hd ha hv hu
  have cp : c/V+0/U ≤ c/min U V := by
    rw [zero_div,add_zero]
    exact div_le_div_of_nonneg_left h.hc.le (lt_min h.hu h.hv) (min_le_right _ _)
  have cq : 0/V+c/U ≤ c/min U V := by
    rw [zero_div,zero_add]
    exact div_le_div_of_nonneg_left h.hc.le (lt_min h.hu h.hv) (min_le_left _ _)
  filter_upwards [h.eq,small_pos h.ul h.hu,small_pos h.vl h.hv,
    hu.eventually (gt_mem_nhds zero_lt_one),hv.eventually (gt_mem_nhds zero_lt_one),
    row_at h h₁ hl hr hA hB c 0 cp,row_at h h₂ hl hr hA hB c 0 cp,
    row_at h h₁ hl hr hA hB 0 c cq,row_at h h₂ hl hr hA hB 0 c cq]
    with k hdim up vp u1 v1 p₁ p₂ q₁ q₂
  have dim : Dim n (K k) := ⟨h.dim,hdim.2.1,hdim.1⟩
  have s : Seed (e k) (R k) (T k) (K k) (u k) (v k) (l k) (r k) :=
    seed up vp u1 v1 hdim.2.2
  rcases le_total (L (u k) (v k)) (L (v k) (u k)) with hx|hx
  · have heq : 0*L (u k) (v k)+c*L (v k) (u k) = c*W (u k) (v k) := by
      rw [W,max_eq_right hx,zero_mul,zero_add]
    exact assemble dim (paid s heq) (q₁ s) (q₂ s)
  · have heq : c*L (u k) (v k)+0*L (v k) (u k) = c*W (u k) (v k) := by
      rw [W,max_eq_left hx,zero_mul,add_zero]
    exact assemble dim (paid s heq) (p₁ s) (p₂ s)

end Iarn4.Sharp
end

/-! ## 24 · Path -/

/-! Parameterizing near the critical energy. Local continuity and the
intermediate value theorem give estimates for every nearby energy,
without requiring a monotone parameterization. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Iarn4.Sharp
open Real Filter Topology
open Iarn4.Binary (S F)
local notation "ℱ" => 𝓝[>] (0 : ℝ)

def energy (A : ℝ → ℝ) (k : ℝ) : ℝ :=
  (1-k)*√(1+(1-A k)^2)/(√(1+(1-A k)^2)+1+(1-k)*(1-A k))

def rad (A : ℝ → ℝ) (k : ℝ) : ℝ :=
  energy A k * (1-A k)/√(1+(1-A k)^2)

structure Smooth (A : ℝ → ℝ) : Prop where
  zero : A 0 = 0
  cont : ∀ᶠ k in 𝓝 (0:ℝ), ContinuousAt A k
  slope : ∃ a, Tendsto (fun k => A k/k) (𝓝[>] 0) (𝓝 a)

namespace PathAux
variable {A : ℝ → ℝ}

def w (A : ℝ → ℝ) (k : ℝ) := √(1+(1-A k)^2)
def den (A : ℝ → ℝ) (k : ℝ) := w A k+1+(1-k)*(1-A k)
def s (A : ℝ → ℝ) (k : ℝ) := (1-k)/den A k

theorem w_pos (A : ℝ → ℝ) (k : ℝ) : 0 < w A k := by unfold w; positivity
theorem w_sq (A : ℝ → ℝ) (k : ℝ) : (w A k)^2 = 1+(1-A k)^2 :=
  Real.sq_sqrt (by positivity)

theorem den_pos {k : ℝ} (hk : k < 1) (ha : A k < 1) : 0 < den A k :=
  add_pos (add_pos (w_pos _ _) one_pos) (mul_pos (sub_pos.mpr hk) (sub_pos.mpr ha))

theorem w_zero (h : Smooth A) : w A 0 = √2 := by
  norm_num [w,h.zero]

theorem e_zero (h : Smooth A) : energy A 0 = ec := by
  change (1-0)*w A 0/den A 0 = ec
  rw [den,w_zero h,h.zero,sub_zero,one_mul,one_mul,div_eq_iff (by positivity)]
  unfold ec
  linarith only [sqrt2sq]

theorem e_cont {k : ℝ} (hk : k < 1) (ha : A k < 1) (h : ContinuousAt A k) :
    ContinuousAt (energy A) k := by
  have hw : ContinuousAt (w A) k := by unfold w; fun_prop
  have hd : ContinuousAt (den A) k := by unfold den; fun_prop
  have ht : ContinuousAt (fun z : ℝ => (1-z)*w A z) k := by fun_prop
  exact ht.div hd (den_pos hk ha).ne'

theorem reg (h : Smooth A) :
    Tendsto (energy A) ℱ (𝓝 ec) ∧ Tendsto (rad A) ℱ (𝓝 (ec/√2)) ∧
      ∀ᶠ k in ℱ, k < 1 ∧ A k < 1 ∧ ContinuousAt (energy A) k := by
  have hc : ContinuousAt A 0 := h.cont.self_of_nhds
  have ha : A 0 < 1 := by rw [h.zero]; norm_num
  have he := e_cont zero_lt_one ha hc
  have hr : ContinuousAt (rad A) 0 := by
    have hw : ContinuousAt (w A) 0 := by unfold w; fun_prop
    have ht : ContinuousAt (fun k => energy A k*(1-A k)) 0 := by fun_prop
    exact ht.div hw (w_pos _ _).ne'
  have hr0 : rad A 0 = ec/√2 := by
    change energy A 0*(1-A 0)/w A 0 = _
    rw [e_zero h,h.zero,w_zero h,sub_zero,mul_one]
  refine ⟨?_,?_,?_⟩
  · rw [← e_zero h]
    exact he.tendsto.mono_left nhdsWithin_le_nhds
  · rw [← hr0]
    exact hr.tendsto.mono_left nhdsWithin_le_nhds
  · apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [gt_mem_nhds zero_lt_one,hc.tendsto.eventually (gt_mem_nhds ha),
      h.cont] with k hk hA hcont
    exact ⟨hk,hA,e_cont hk hA hcont⟩

theorem point {k : ℝ} (hk : k < 1) (ha : A k < 1) :
    0 < rad A k ∧ rad A k < energy A k ∧
    1-rad A k/S (energy A k) (rad A k) = A k ∧
    F (energy A k) (rad A k) = k*(1-rad A k) ∧
    delta (energy A k) = k*(1-rad A k)-s A k*(A k)^2/(√2*w A k+2-A k) := by
  have hw := w_pos A k
  have hsq := w_sq A k
  have hd := den_pos hk ha
  have hs : 0 < s A k := div_pos (sub_pos.mpr hk) hd
  have he : energy A k = s A k*w A k := by
    change (1-k)*w A k/den A k = _
    rw [s,div_mul_eq_mul_div]
  have hr : rad A k = s A k*(1-A k) := by
    change energy A k*(1-A k)/w A k = _
    rw [he,div_eq_iff hw.ne']
    ring
  have hS : S (energy A k) (rad A k) = s A k := by
    unfold S
    rw [he,hr,mul_pow,mul_pow,hsq,
      show (s A k)^2*(1+(1-A k)^2)-(s A k)^2*(1-A k)^2 = (s A k)^2 by ring,
      Real.sqrt_sq hs.le]
  have hf : F (energy A k) (rad A k) = k*(1-rad A k) := by
    have eq : s A k*den A k = 1-k := div_mul_cancel₀ _ hd.ne'
    unfold den at eq
    unfold F
    rw [hS,he,hr]
    linarith only [eq]
  refine ⟨hr.symm ▸ mul_pos hs (sub_pos.mpr ha),?_,?_,hf,?_⟩
  · rw [hr,he]
    apply mul_lt_mul_of_pos_left _ hs
    nlinarith only [hw,hsq,ha]
  · rw [hS,hr,mul_div_cancel_left₀ _ hs.ne']
    ring
  · have dp : 0 < √2*w A k+2-A k := by linarith only [ha,mul_pos (show 0 < (√2:ℝ) by positivity) hw]
    have eq : (A k)^2/(√2*w A k+2-A k) = √2*w A k-2+A k := by
      rw [div_eq_iff dp.ne',
        show (√2*w A k-2+A k)*(√2*w A k+2-A k) =
          (√2)^2*(w A k)^2-(2-A k)^2 by ring,sqrt2sq,hsq]
      ring
    rw [← hf,mul_div_assoc,eq,delta,F,hS,he,hr]
    ring

theorem delta_lim (h : Smooth A) :
    Tendsto (fun k => delta (energy A k)/k) ℱ (𝓝 (1/√2)) := by
  obtain ⟨_,hr,hreg⟩ := reg h
  obtain ⟨a,hsl⟩ := h.slope
  have hc : ContinuousAt A 0 := h.cont.self_of_nhds
  have ha : Tendsto A ℱ (𝓝 0) := by
    have hl := hc.tendsto
    rw [h.zero] at hl
    exact hl.mono_left nhdsWithin_le_nhds
  have hw : ContinuousAt (w A) 0 := by unfold w; fun_prop
  have hs : ContinuousAt (s A) 0 := by
    have hd : ContinuousAt (den A) 0 := by unfold den; fun_prop
    have ht : ContinuousAt (fun k : ℝ => 1-k) 0 := by fun_prop
    exact ht.div hd (den_pos zero_lt_one (by rw [h.zero]; norm_num : A 0 < 1)).ne'
  have ht : Tendsto (w A) ℱ (𝓝 (√2)) := by
    rw [← w_zero h]
    exact hw.tendsto.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (s A) ℱ (𝓝 (s A 0)) := hs.tendsto.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun _ : ℝ => (1:ℝ)) ℱ (𝓝 1) := tendsto_const_nhds
  have hz := ((hp.mul ha).mul hsl).div (((ht.const_mul (√2)).add_const 2).sub ha)
    (by rw [sub_zero]; positivity)
  have hl := (h₁.sub hr).sub hz
  have val : 1-ec/√2 = 1/√2 := by unfold ec; field_simp; ring
  simp only [mul_zero,zero_mul,zero_div,sub_zero,val] at hl
  refine hl.congr' ?_
  have pos : ∀ᶠ k : ℝ in ℱ, 0 < k := self_mem_nhdsWithin
  filter_upwards [pos,hreg] with k hk hh
  change 1-rad A k-s A k*A k*(A k/k)/(√2*w A k+2-A k) = _
  rw [(point hh.1 hh.2.1).2.2.2.2,sub_div,mul_div_cancel_left₀ _ hk.ne']
  ring

end PathAux
open PathAux

theorem path {A : ℝ → ℝ} (h : Smooth A) :
    Tendsto (energy A) (𝓝[>] 0) (𝓝 ec) ∧ Tendsto (rad A) (𝓝[>] 0) (𝓝 (ec/√2)) ∧
    ∀ᶠ k in 𝓝[>] 0, 0 < rad A k ∧ rad A k < energy A k ∧ energy A k < ec ∧
      1-rad A k/Binary.S (energy A k) (rad A k) = A k ∧
      Binary.F (energy A k) (rad A k) = k*(1-rad A k) := by
  obtain ⟨he,hr,hreg⟩ := reg h
  refine ⟨he,hr,?_⟩
  have hp : ∀ᶠ k : ℝ in ℱ, 0 < k := self_mem_nhdsWithin
  filter_upwards [hreg,hp,(delta_lim h).eventually (lt_mem_nhds (by positivity : (0:ℝ) < 1/√2))]
      with k hh hk hd
  obtain ⟨a,b,c,d,_⟩ := point hh.1 hh.2.1
  refine ⟨a,b,?_,c,d⟩
  have hz : 0 < delta (energy A k) := (div_pos_iff_of_pos_right hk).mp hd
  unfold delta at hz
  apply (mul_lt_mul_iff_right₀ (show (0:ℝ) < 1+√2 by positivity)).mp
  unfold ec
  linarith only [sqrt2sq,hz]

/-- Pass from the parameter to the full interval below the critical energy. -/
theorem lift_path {A : ℝ → ℝ} {n b : ℕ} {c d : ℝ} (h : Smooth A)
    (hG : ∀ᶠ k in 𝓝[>] 0, c*k*(k^b)^2 ≤ G n (energy A k))
    (hd : d < c*(√2)^(2*b+1)) :
    ∀ᶠ e in 𝓝[<] ec, d < G n e / delta e^(2*b+1) := by
  have hi : Tendsto (fun k => k/delta (energy A k)) ℱ (𝓝 (√2)) := by
    have hh := (delta_lim h).inv₀ (by positivity)
    simp only [inv_div,div_one] at hh
    exact hh
  have lim := (hi.pow (2*b+1)).const_mul c
  have small : ∀ᶠ k : ℝ in ℱ, ContinuousAt (energy A) k ∧ energy A k < ec ∧
      d < G n (energy A k)/delta (energy A k)^(2*b+1) := by
    filter_upwards [(reg h).2.2,(path h).2.2,hG,lim.eventually (lt_mem_nhds hd)] with k hc he hg hl
    have lt := he.2.2.1
    refine ⟨hc.2.2,lt,lt_of_lt_of_le hl ?_⟩
    change c*(k/delta (energy A k))^(2*b+1) ≤ _
    rw [div_pow,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (pow_pos (delta_pos lt) _).le
    rw [show c*k^(2*b+1)=c*k*(k^b)^2 by rw [pow_succ,mul_comm 2 b,pow_mul]; ring]
    exact hg
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp small
  have up : 0 < u := hu
  have hu' := hsub (Set.right_mem_Ioc.mpr up)
  have co : ContinuousOn (energy A) (Set.Icc 0 u) := by
    intro k hk
    apply ContinuousAt.continuousWithinAt
    rcases hk.1.eq_or_lt with hz|hz
    · subst k
      exact e_cont zero_lt_one (by rw [h.zero]; norm_num) h.cont.self_of_nhds
    · exact (hsub (show k ∈ Set.Ioc 0 u from ⟨hz,hk.2⟩)).1
  have base : energy A u < ec := hu'.2.1
  have above : ∀ᶠ e : ℝ in 𝓝[<] ec, energy A u < e :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds base)
  have below : ∀ᶠ e : ℝ in 𝓝[<] ec, e < ec := self_mem_nhdsWithin
  filter_upwards [above,below] with e h₁ h₂
  obtain ⟨k,hk,rfl⟩ := intermediate_value_Icc' up.le co
    (show e ∈ Set.Icc (energy A u) (energy A 0) from ⟨h₁.le,by rw [e_zero h]; exact h₂.le⟩)
  have hp : 0 < k := hk.1.lt_of_ne (by
    intro eq
    subst k
    rw [e_zero h] at h₂
    exact lt_irrefl _ h₂)
  exact (hsub (show k ∈ Set.Ioc 0 u from ⟨hp,hk.2⟩)).2.2

end Iarn4.Sharp
end

/-! ## 25 · Join -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Iarn4.Sharp
open Real Binary

private theorem circle_support {e R r : ℝ} (hr : R < e) (hr0 : 0 ≤ R)
    (hr' : r ≤ e) (hr0' : 0 ≤ r) :
    0 ≤ (1-R/S e R-1)*(r-R)+S e R-S e r := by
  have hR : 0 < e^2-R^2 := by nlinarith only [hr, hr0]
  have hr2 : 0 ≤ e^2-r^2 := by nlinarith only [hr', hr0']
  have hs : 0 < S e R := sqrt_pos.mpr hR
  have hrS : S e R ^ 2 = e^2-R^2 := sq_sqrt hR.le
  have hrS' : S e r ^ 2 = e^2-r^2 := sq_sqrt hr2
  have hgrad : R/S e R*S e R = R := div_mul_cancel₀ _ hs.ne'
  apply le_of_mul_le_mul_right _ hs
  linarith only [sq_nonneg (S e R-S e r),sq_nonneg (r-R),hrS,hrS',
    congrArg (fun a : ℝ => a*(r-R)) hgrad]

/- The contact weights cancel both slopes. Multiplying each weight by
   the row's cost D converts this cancellation into a bound on the payoff. -/
private theorem mix_gap {e R T g m1 m2 m3 d1 d2 d3 D1 D2 D3 p q r t : ℝ}
    {x1 x2 x3 y1 y2 y3 Z : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1)
    (hd : p*d1+(1-p)*d2=0) (hd3 : d3=0)
    (hm : (1-q)*(p*m1+(1-p)*m2)+q*m3 = 1-R/S e R)
    (hz : 0 < Z) (heq : Z = (1-q)*p*D1 + (1-q)*(1-p)*D2 + q*D3)
    (hs : 0 ≤ (1-R/S e R-1)*(r-R)+S e R-S e r)
    (h1 : D1*g+(m1-1)*(r-R)+d1*(t-T)+S e R-S e r ≤ D1*(x1-y1))
    (h2 : D2*g+(m2-1)*(r-R)+d2*(t-T)+S e R-S e r ≤ D2*(x2-y2))
    (h3 : D3*g+(m3-1)*(r-R)+d3*(t-T)+S e R-S e r ≤ D3*(x3-y3)) :
    g ≤ ((1-q)*p*D1/Z*x1 + (1-q)*(1-p)*D2/Z*x2 + q*D3/Z*x3) -
      ((1-q)*p*D1/Z*y1 + (1-q)*(1-p)*D2/Z*y2 + q*D3/Z*y3) := by
  have hq' := sub_pos.mpr hq1
  have hp' := sub_pos.mpr hp1
  have l1 := mul_le_mul_of_nonneg_left h1 (mul_pos hq' hp).le
  have l2 := mul_le_mul_of_nonneg_left h2 (mul_pos hq' hp').le
  have l3 := mul_le_mul_of_nonneg_left h3 hq.le
  field_simp
  linarith only [l1,l2,l3,hs,congrArg (fun z => z*g) heq,
    congrArg (fun m => m*(r-R)) hm,congrArg (fun d => (1-q)*d*(t-T)) hd,
    congrArg (fun d => q*d*(t-T)) hd3]

theorem join_rows {n : ℕ} {e R T g m1 m2 m3 d1 d2 d3 D1 D2 D3 p q r12 t12 r13 t13 r23 t23 : ℝ}
    (he : 0 < e) (hc : e < ec) (hr : R < e) (hr0 : 0 ≤ R)
    (r1 : Row n e R T g m1 d1 D1) (r2 : Row n e R T g m2 d2 D2)
    (r3 : Row n e R T g m3 d3 D3)
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1)
    (hd : p*d1+(1-p)*d2=0) (hd3 : d3=0)
    (hm : (1-q)*(p*m1+(1-p)*m2)+q*m3 = 1-R/Binary.S e R)
    (h1 : 0 < D1) (h2 : 0 < D2) (h3 : 0 < D3)
    (z12 : |t12| ≤ r12 ∧ r12 ≤ e) (z13 : |t13| ≤ r13 ∧ r13 ≤ e)
    (z23 : |t23| ≤ r23 ∧ r23 ≤ e)
    (f12 : Fit e r12 t12 r1.P r1.Q) (f13 : Fit e r13 t13 r1.P r1.Q)
    (f21 : Fit e r12 t12 r2.P r2.Q) (f23 : Fit e r23 t23 r2.P r2.Q)
    (f31 : Fit e r13 t13 r3.P r3.Q) (f32 : Fit e r23 t23 r3.P r3.Q) : g ≤ G n e := by
  let P : Fin 3 → Fin n → ℝ := ![r1.P,r2.P,r3.P]
  let Q : Fin 3 → Fin n → ℝ := ![r1.Q,r2.Q,r3.Q]
  let X : Fin 3 → Fin n → ℝ := ![r1.X,r2.X,r3.X]
  let Y : Fin 3 → Fin n → ℝ := ![r1.Y,r2.Y,r3.Y]
  let Z := (1-q)*p*D1 + (1-q)*(1-p)*D2 + q*D3
  have hq' := sub_pos.mpr hq1
  have hp' := sub_pos.mpr hp1
  have hz : 0 < Z := by unfold Z; positivity
  let w : Fin 3 → ℝ := ![(1-q)*p*D1/Z,(1-q)*(1-p)*D2/Z,q*D3/Z]
  have pairs (i j : Fin 3) : ∃ r t, (|t| ≤ r ∧ r ≤ e) ∧
      Fit e r t (P i) (Q i) ∧ Fit e r t (P j) (Q j) := by
    fin_cases i <;> fin_cases j
    · exact ⟨_,_,z12,f12,f12⟩
    · exact ⟨_,_,z12,f12,f21⟩
    · exact ⟨_,_,z13,f13,f31⟩
    · exact ⟨_,_,z12,f21,f12⟩
    · exact ⟨_,_,z12,f21,f21⟩
    · exact ⟨_,_,z23,f23,f32⟩
    · exact ⟨_,_,z13,f31,f13⟩
    · exact ⟨_,_,z23,f32,f23⟩
    · exact ⟨_,_,z13,f31,f31⟩
  have ht : Two e P Q := by
    intro i j
    obtain ⟨r,t,z,fi,fj⟩ := pairs i j
    apply sufficient he.le hc.le
    refine ⟨r,t,z.1,z.2,?_⟩
    intro b
    cases b
    · exact fj
    · exact fi
  apply le_csSup (achievable_bounded e n)
  refine ⟨Fin 3,inferInstance,P,Q,ht,w,X,Y,?_,?_⟩
  · refine ⟨?_,?_,?_,?_⟩
    · intro i
      fin_cases i
      · exact (div_pos (mul_pos (mul_pos hq' hp) h1) hz).le
      · exact (div_pos (mul_pos (mul_pos hq' hp') h2) hz).le
      · exact (div_pos (mul_pos hq h3) hz).le
    · rw [Fin.sum_univ_three]
      change (1-q)*p*D1/Z+(1-q)*(1-p)*D2/Z+q*D3/Z = 1
      rw [← add_div,← add_div,div_self hz.ne']
    · intro i
      fin_cases i
      · exact r1.xb
      · exact r2.xb
      · exact r3.xb
    · intro i
      fin_cases i
      · exact r1.yb
      · exact r2.yb
      · exact r3.yb
  · intro U V hu
    obtain ⟨r,t,htr,hre,hfit⟩ := necessary_all hu
    have hs := circle_support hr hr0 hre ((abs_nonneg _).trans htr)
    unfold Pay
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    exact mix_gap hp hp1 hq hq1 hd hd3 hm hz rfl hs
      (r1.gap r t _ _ htr hre (hfit 0))
      (r2.gap r t _ _ htr hre (hfit 1))
      (r3.gap r t _ _ htr hre (hfit 2))

end Iarn4.Sharp
end

/-! ## 26 · Profiles -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Iarn4.Sharp
open Real Filter Topology
namespace Make
open Binary (M D F S W)
local notation "ℱ" => 𝓝[>] (0 : ℝ)
variable {h c t p q : ℝ} {n b : ℕ}

structure Profile (n b : ℕ) (h t : ℝ) where
  s : ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  U : ℝ
  V : ℝ
  z : ℝ → ℝ
  dim : n = 2 ∨ n = 3
  up : 0 < U
  vp : 0 < V
  ul : Tendsto (fun k => u k/k) ℱ (𝓝 U)
  vl : Tendsto (fun k => v k/k) ℱ (𝓝 V)
  zc : Continuous z
  deq : ∀ k, D (u k) (v k) = k*s/2
  meq : ∀ᶠ k in ℱ, M (u k) (v k) = k*(t+h*s/2) + k^b*z k
  atom : ∀ (R : ℝ → ℝ), Tendsto R ℱ (𝓝 (ec/√2)) → ∃ K : ℝ → ℝ,
    Tendsto K ℱ (𝓝 0) ∧ ∀ᶠ k in ℱ, 0 ≤ K k ∧ (K k=0 ∨ n=3) ∧
    (1-R k+h*(1-R k)-K k)*u k+(1-R k-h*(1-R k)-K k)*v k =
      (k*(1-R k)-K k)*(1+u k*v k)

def scale (h s k : ℝ) :=
  ((1+h*s)-(k*s/2)^2)/(1+√(1-k^2*((1+h*s)-(k*s/2)^2)))
def left (h s k : ℝ) := scale h s k - s/2
def right (h s k : ℝ) := scale h s k + s/2
def coef (h s k : ℝ) := left h s k * right h s k / 2

theorem scale_cont (h s : ℝ) : Continuous (scale h s) := by
  unfold scale; fun_prop (disch := intro k; positivity)
theorem coef_cont (h s : ℝ) : Continuous (coef h s) := by
  have := scale_cont h s
  unfold coef left right; fun_prop

theorem expand (h s : ℝ) :
    ∀ᶠ k in ℱ, scale h s k = (1+h*s)/2 + k^2*coef h s k := by
  let x := fun k : ℝ => (1+h*s)-(k*s/2)^2
  have hc : Continuous (fun k : ℝ => 1-k^2*x k) := by unfold x; fun_prop
  have ht : Tendsto (fun k : ℝ => 1-k^2*x k) ℱ (𝓝 1) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  filter_upwards [ht.eventually (lt_mem_nhds zero_lt_one)] with k hk
  let m := scale h s k
  let r := √(1-k^2*x k)
  have h1 : m*(1+r) = x k := div_mul_cancel₀ _ (by positivity)
  have h2 : r^2 = 1-k^2*x k := sq_sqrt hk.le
  have h3 : m*(1-r) = k^2*m^2 := by
    apply mul_right_cancel₀ (show 1+r ≠ 0 by unfold r; positivity)
    linear_combination -m*h2 - k^2*m*h1
  change m = (1+h*s)/2 + k^2*((m-s/2)*(m+s/2)/2)
  unfold x at h1
  linarith only [h1,h3]

theorem prof {s : ℝ} (hn : n=2 ∨ n=3)
    (hu : 0 < (1+h*s-s)/2) (hv : 0 < (1+h*s+s)/2)
    (z : ℝ → ℝ) (hz : Continuous z)
    (heq : ∀ k : ℝ, k*t+k^b*z k=k/2+k^3*coef h s k) :
    ∃ r : Profile n b h t, r.s=s ∧ min r.U r.V = min ((1+h*s-s)/2) ((1+h*s+s)/2) ∧ r.z 0=z 0 := by
  let u := fun k => k*left h s k
  let v := fun k => k*right h s k
  have hm : ∀ k, M (u k) (v k) = k*scale h s k := by
    intro k; unfold M u v left right; ring
  have hl : Tendsto (scale h s) ℱ (𝓝 ((1+h*s)/2)) := by
    have hx : scale h s 0 = (1+h*s)/2 := by norm_num [scale]
    rw [← hx]
    exact ((scale_cont h s).tendsto 0).mono_left nhdsWithin_le_nhds
  have h0 : ∀ᶠ k in ℱ, 0 < k := self_mem_nhdsWithin
  have ul : Tendsto (fun k => u k/k) ℱ (𝓝 ((1+h*s-s)/2)) := by
    rw [show (1+h*s-s)/2=(1+h*s)/2-s/2 by ring]
    exact (hl.sub_const (s/2)).congr' (h0.mono fun k hk => (mul_div_cancel_left₀ _ hk.ne').symm)
  have vl : Tendsto (fun k => v k/k) ℱ (𝓝 ((1+h*s+s)/2)) := by
    rw [show (1+h*s+s)/2=(1+h*s)/2+s/2 by ring]
    exact (hl.add_const (s/2)).congr' (h0.mono fun k hk => (mul_div_cancel_left₀ _ hk.ne').symm)
  refine ⟨⟨s,u,v,_,_,z,hn,hu,hv,ul,vl,hz,?_,?_,?_⟩,rfl,rfl,rfl⟩
  · intro k; unfold D u v left right; ring
  · filter_upwards [expand h s] with k hk
    rw [hm,hk]; linarith only [heq k]
  · intro R _
    refine ⟨fun _ => 0,tendsto_const_nhds,?_⟩
    filter_upwards [expand h s] with k hk
    refine ⟨le_rfl,Or.inl rfl,?_⟩
    unfold coef left right at hk
    unfold u v left right
    linear_combination 2*k*(1-R k)*hk

theorem binary_profile {s : ℝ}
    (hu : 0 < 1+h*s-s) (hv : 0 < 1+h*s+s) :
    ∃ r : Profile 2 3 h (1/2), r.s=s ∧ min r.U r.V = min ((1+h*s-s)/2) ((1+h*s+s)/2) ∧
      r.z 0 = (1+2*h*s-(1-h^2)*s^2)/8 := by
  obtain ⟨r,a,b',c'⟩ := prof (n:=2) (b:=3) (t:=1/2) (Or.inl rfl)
    (half_pos hu) (half_pos hv) _ (coef_cont h s) (fun k => by ring)
  refine ⟨r,a,b',?_⟩
  rw [c']
  norm_num [coef,left,right,scale]; ring

theorem ternary_profile {s : ℝ} (hs : |s| < 1) :
    ∃ r : Profile 3 1 0 0, r.s=s ∧ min r.U r.V = (1-|s|)/2 ∧ r.z 0 = 1/2 := by
  have h1 : 0 < (1+0*s-s)/2 := by linarith only [(abs_lt.mp hs).2]
  have h2 : 0 < (1+0*s+s)/2 := by linarith only [(abs_lt.mp hs).1]
  obtain ⟨r,a,b',c'⟩ := prof (n:=3) (b:=1) (t:=0) (Or.inr rfl) h1 h2
    (fun k => 1/2+k^2*coef 0 s k) (by have := coef_cont 0 s; fun_prop) (fun k => by ring)
  refine ⟨r,a,b'.trans ?_,by simpa using c'⟩
  rcases le_total s 0 with h|h
  · rw [abs_of_nonpos h,min_eq_right (by linarith)]; ring
  · rw [abs_of_nonneg h,min_eq_left (by linarith)]; ring

theorem center_profile :
    ∃ r : Profile 3 1 0 0, r.s=0 ∧ min r.U r.V=1/8 ∧ r.z 0=1/8 := by
  have h0 : ∀ᶠ k in ℱ, 0 < k := self_mem_nhdsWithin
  have ht : Tendsto (fun k : ℝ => k/8/k) ℱ (𝓝 (1/8)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h0] with k hk; field_simp
  refine ⟨⟨0,fun k => k/8,fun k => k/8,1/8,1/8,fun _ => 1/8,Or.inr rfl,by norm_num,
    by norm_num,ht,ht,continuous_const,fun k => by unfold D; ring,
    Eventually.of_forall fun k => by unfold M; ring,?_⟩,rfl,min_self _,rfl⟩
  intro R hr
  let y := fun k : ℝ => 1+(k/8)*(k/8)
  let K := fun k => k*(1-R k)*(y k-1/4)/(y k-k/4)
  have tk : Tendsto (fun k : ℝ => k) ℱ (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ty : Tendsto y ℱ (𝓝 1) := by
    simpa [y] using ((show Continuous y by unfold y; fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have tden := ty.sub (tk.div_const 4)
  have hrc : ec/√2 < 1 := (div_lt_one (by positivity)).mpr (by unfold ec; linarith)
  refine ⟨K,?_,?_⟩
  · simpa only [zero_mul, zero_div] using! (((tk.mul (tendsto_const_nhds.sub hr)).mul (ty.sub_const (1/4))).div tden
      (by norm_num) : Tendsto K ℱ (𝓝 _))
  filter_upwards [h0,hr.eventually (gt_mem_nhds hrc),
    tden.eventually (lt_mem_nhds (show (0:ℝ)<1-0/4 by norm_num))] with k hk hR hy
  have hyy : 1/4 < y k := by unfold y; nlinarith [sq_nonneg (k/8)]
  have hden : 0 < y k-k/4 := hy
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hR.le))
    (sub_nonneg.mpr hyy.le)) hden.le,Or.inr rfl,?_⟩
  have hK : K k*(y k-k/4) = k*(1-R k)*(y k-1/4) := div_mul_cancel₀ _ hden.ne'
  unfold y at hK
  linarith only [hK]

end Make

end Iarn4.Sharp
end

/-! ## 27 · Build -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Iarn4.Sharp
open Real Filter Topology
namespace Make
open Binary (M D F S W)
local notation "ℱ" => 𝓝[>] (0 : ℝ)
variable {h c t p q : ℝ} {n b : ℕ}

def center (b : ℕ) (t : ℝ) (a : ℝ → ℝ) := fun k : ℝ => k*t+k^b*a k
def move (h x τ : ℝ) (b : ℕ) := fun k : ℝ => -h*x+k^(b-1)*τ
def side (h : ℝ) (A : ℝ → ℝ) := fun k => h*(1-rad A k)

variable {a A : ℝ → ℝ}
theorem smooth (hb : 0 < b) (ha : Continuous a) (t : ℝ) : Smooth (center b t a) := by
  refine ⟨by simp [center,zero_pow hb.ne'],Eventually.of_forall (fun k => ?_),?_⟩
  · unfold center; fun_prop
  refine ⟨t+(0:ℝ)^(b-1)*a 0,?_⟩
  have f : Continuous (fun k : ℝ => t+k^(b-1)*a k) := by fun_prop
  apply ((f.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [show ∀ᶠ k in ℱ, 0 < k from self_mem_nhdsWithin] with k hk
  unfold center
  rw [eq_div_iff hk.ne',show k^b=k^(b-1)*k by rw [← pow_succ,Nat.sub_add_cancel hb]]
  ring

theorem side_limit (hh : |h| < ec) (hs : Smooth A) :
    |h*(1-ec/√2)| < ec/√2 ∧ Tendsto (side h A) ℱ (𝓝 (h*(1-ec/√2))) := by
  constructor
  · have hp : (0:ℝ) < √2 := by positivity
    have eq : 1-ec/√2=1/√2 := by unfold ec; field_simp; ring
    rw [eq,abs_mul,abs_of_pos (one_div_pos.mpr hp),← mul_div_assoc,mul_one]
    exact (div_lt_div_iff_of_pos_right hp).mpr hh
  · exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (path hs).2.1)

theorem room (hh : |h| < ec) (hs : Smooth A) (hb : 0 < b) (x τ : ℝ) :
    ∀ᶠ k in ℱ, |side h A k+k^b*move h x τ b k| ≤ rad A k+k^b*x ∧ rad A k+k^b*x ≤ energy A k := by
  have ht : Tendsto (fun k : ℝ => k^b) ℱ (𝓝 0) := by
    simpa [zero_pow hb.ne'] using! ((continuous_id'.pow b).tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨he,hr,_⟩ := path hs
  obtain ⟨hl,ht'⟩ := side_limit hh hs
  have hg := (show Continuous (move h x τ b) by unfold move; fun_prop).tendsto 0
  have left := (ht'.add (ht.mul (hg.mono_left nhdsWithin_le_nhds))).abs
  have right := hr.add (ht.mul_const x)
  have hrc : ec/√2 < ec := (div_lt_iff₀ (by positivity : 0 < √2)).mpr
    (by nlinarith only [mul_pos ec_pos (sub_pos.mpr sqrt2lo)])
  filter_upwards [left.eventually_lt right (by simpa using hl),
    right.eventually_lt he (by simpa using hrc)] with k h₁ h₂
  exact ⟨h₁.le,h₂.le⟩

theorem width (r : Profile n b h t) : ∀ᶠ k in ℱ, 0 < W (r.u k) (r.v k)/2 := by
  have hk : Tendsto (fun k : ℝ => k) ℱ (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto r.u ℱ (𝓝 0) := by
    have ht := r.ul.mul hk
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [show ∀ᶠ k in ℱ, 0 < k from self_mem_nhdsWithin] with k e
    exact div_mul_cancel₀ _ e.ne'
  have hv : Tendsto r.v ℱ (𝓝 0) := by
    have ht := r.vl.mul hk
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [show ∀ᶠ k in ℱ, 0 < k from self_mem_nhdsWithin] with k e
    exact div_mul_cancel₀ _ e.ne'
  filter_upwards [(hu.mul hv).eventually (gt_mem_nhds (show (0:ℝ)*0<1 by norm_num)),
    r.vl.eventually (lt_mem_nhds r.vp),show ∀ᶠ k in ℱ, 0 < k from self_mem_nhdsWithin]
    with k e v p
  exact half_pos (Binary.Wpos (by have hl := (lt_div_iff₀ p).mp v; simpa using hl) e)

def Margin (r : Profile n b h t) (c a x τ : ℝ) :=
  B*x^2/2+c/(2*min r.U r.V) < (a-r.z 0)*x-r.s*τ/2

theorem offset (r : Profile n b h t) (hb : 0 < b) (ha : Continuous a)
    {x τ : ℝ} (hm : Margin r c (a 0) x τ) :
    Offset b c (energy (center b t a)) (rad (center b t a)) r.u r.v r.U r.V x
      (move h x τ b) := by
  have hmv : Continuous (move h x τ b) := by unfold move; fun_prop
  refine ⟨_,_,(hmv.tendsto 0).mono_left nhdsWithin_le_nhds,?_,hm⟩
  have ht : Continuous (fun k => (a k-r.z k)*x-r.s*τ/2) := by have := r.zc; fun_prop
  apply ((ht.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [(path (smooth hb ha t)).2.2,r.meq,show ∀ᶠ k in ℱ, 0 < k from self_mem_nhdsWithin]
    with k hp he hk
  rw [hp.2.2.2.1,he,r.deq,eq_div_iff (pow_pos hk b).ne']
  unfold center move
  rw [show k^b=k^(b-1)*k by rw [← pow_succ,Nat.sub_add_cancel hb]]
  ring

theorem data (r : Profile n b h t) (hh : |h| < ec) (hs : Smooth A) (hb : 0 < b) (hc : 0 < c) :
    ∃ K, RowData n b c (energy A) (rad A) (side h A) r.u r.v K r.U r.V (h*(1-ec/√2)) := by
  obtain ⟨he,hr,hpath⟩ := path hs
  obtain ⟨ht,hl⟩ := side_limit hh hs
  obtain ⟨K,hK,eq⟩ := r.atom _ hr
  refine ⟨K,r.dim,hb,hc,r.up,r.vp,ht,he,hr,hl,r.ul,r.vl,hK,?_⟩
  filter_upwards [hpath,eq] with k hp hk
  rw [hp.2.2.2.2]
  exact hk

end Make

end Iarn4.Sharp
end

/-! ## 28 · Match -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Iarn4.Sharp
open Real Filter Topology
namespace Make
open Binary (M D F S W)
local notation "ℱ" => 𝓝[>] (0 : ℝ)
variable {h c t p q : ℝ} {n b : ℕ}

def mix (p q : ℝ) (r₁ r₂ r₃ : Profile n b h t) (k : ℝ) :=
  (1-q)*(p*r₁.z k+(1-p)*r₂.z k)+q*r₃.z k

def fee (r : Profile n b h t) (c : ℝ) := c/(2*min r.U r.V)

theorem arrange (r₁ r₂ r₃ : Profile n b h t) (hp : 0 < p) (hp' : p < 1)
    (hs : 0 < r₁.s) (hn : p*r₁.s+(1-p)*r₂.s=0) (h0 : r₃.s=0)
    {m : ℝ} (h12 : 2*B*(p*fee r₁ c+(1-p)*fee r₂ c) <
      (m-(p*r₁.z 0+(1-p)*r₂.z 0))^2)
    (h3 : 2*B*fee r₃ c < (m-r₃.z 0)^2) :
    ∃ x y a b' d, Margin r₁ c m x a ∧ Margin r₂ c m x a ∧
    Margin r₁ c m y b' ∧ Margin r₃ c m y b' ∧ Margin r₂ c m y d ∧ Margin r₃ c m y d := by
  let L := p*r₁.z 0+(1-p)*r₂.z 0
  let x := (m-L)/B
  let y := (m-r₃.z 0)/B
  have bp := B_pos
  have xl : x*B=m-L := div_mul_cancel₀ _ bp.ne'
  have yl : y*B=m-r₃.z 0 := div_mul_cancel₀ _ bp.ne'
  have high (τ : ℝ) : Margin r₃ c m y τ := by
    unfold Margin
    rw [h0,zero_mul,zero_div,sub_zero]
    change _ + fee r₃ c < _
    rw [← yl] at h3 ⊢
    apply lt_of_mul_lt_mul_left _ bp.le
    linarith only [h3]
  have neg : r₂.s < 0 := by
    by_contra! h
    linarith only [hn,mul_pos hp hs,mul_nonneg (sub_nonneg.mpr hp'.le) h]
  have any (r : Profile n b h t) (hr : r.s ≠ 0) : ∃ τ, Margin r c m y τ := by
    let z := (m-r.z 0)*y-B*y^2/2-fee r c
    refine ⟨2*(z-1)/r.s,?_⟩
    unfold Margin
    rw [mul_div_cancel₀ _ hr]
    unfold z fee
    linarith
  obtain ⟨b',hb'⟩ := any r₁ hs.ne'
  obtain ⟨d,hd⟩ := any r₂ neg.ne
  let w := fun r : Profile n b h t => (m-r.z 0)*x-B*x^2/2-fee r c
  let a := 2*(w r₁-w r₂)/(r₁.s-r₂.s)
  have eqa : a*(r₁.s-r₂.s)=2*(w r₁-w r₂) := div_mul_cancel₀ _ (by linarith only [neg,hs])
  have eq : w r₁-r₁.s*a/2=w r₂-r₂.s*a/2 := by linarith only [eqa]
  have pos : 0 < (m-L)*x-B*x^2/2-(p*fee r₁ c+(1-p)*fee r₂ c) := by
    change 2*B*_ < (m-L)^2 at h12
    rw [← xl] at h12 ⊢
    apply pos_of_mul_pos_left _ bp.le
    linarith only [h12]
  have tot : 0 < w r₁-r₁.s*a/2 := by
    have avg : p*(w r₁-r₁.s*a/2)+(1-p)*(w r₂-r₂.s*a/2) =
        (m-L)*x-B*x^2/2-(p*fee r₁ c+(1-p)*fee r₂ c) := by
      unfold w L
      linear_combination -a/2 * hn
    rw [← eq] at avg
    linarith only [pos,avg]
  refine ⟨x,y,a,b',d,?_,?_,hb',high _,hd,high _⟩
  · unfold w fee at tot; unfold Margin; linarith only [tot]
  · rw [eq] at tot; unfold w fee at tot; unfold Margin; linarith only [tot]

theorem realize (r₁ r₂ r₃ : Profile n b h t) (hh : |h| < ec) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (hs : 0 < r₁.s) (hn : p*r₁.s+(1-p)*r₂.s=0) (h0 : r₃.s=0)
    (h12 : 2*B*(p*fee r₁ c+(1-p)*fee r₂ c) <
      (q*(r₃.z 0-(p*r₁.z 0+(1-p)*r₂.z 0)))^2)
    (h3 : 2*B*fee r₃ c < ((1-q)*(r₃.z 0-(p*r₁.z 0+(1-p)*r₂.z 0)))^2)
    {d : ℝ} (hd : d < c*(√2)^(2*b+1)) :
    ∀ᶠ e in 𝓝[<] ec, d < G n e / delta e^(2*b+1) := by
  let a := mix p q r₁ r₂ r₃
  have ha : Continuous a := by
    have a₁ := r₁.zc
    have a₂ := r₂.zc
    have a₃ := r₃.zc
    unfold a mix; fun_prop
  let A := center b t a
  have sm : Smooth A := smooth hb ha t
  obtain ⟨x,y,i,j,l,hi,hi',hj,hj',hl,hl'⟩ := arrange (c:=c) (m:=a 0) r₁ r₂ r₃ hp hp' hs hn h0
    (by unfold a mix; linarith only [h12]) (by unfold a mix; linarith only [h3])
  obtain ⟨K₁,m₁⟩ := data r₁ hh sm hb hc
  obtain ⟨K₂,m₂⟩ := data r₂ hh sm hb hc
  obtain ⟨K₃,m₃⟩ := data r₃ hh sm hb hc
  have row₁ := row_exists m₁ (offset r₁ hb ha hi) (offset r₁ hb ha hj)
  have row₂ := row_exists m₂ (offset r₂ hb ha hi') (offset r₂ hb ha hl)
  have row₃ := row_exists m₃ (offset r₃ hb ha hj') (offset r₃ hb ha hl')
  apply lift_path sm _ hd
  filter_upwards [row₁,row₂,row₃,width r₁,width r₂,width r₃,room hh sm hb x i,
    room hh sm hb y j, room hh sm hb y l, (path sm).2.2,r₁.meq,r₂.meq,r₃.meq]
    with k f₁ f₂ f₃ w₁ w₂ w₃ z₁ z₂ z₃ reg e₁ e₂ e₃
  obtain ⟨r,f12,f13⟩ := f₁
  obtain ⟨s,f21,f23⟩ := f₂
  obtain ⟨u,f31,f32⟩ := f₃
  obtain ⟨r0,re,he,gr,_⟩ := reg
  refine join_rows (r0.trans re) he re r0.le r s u hp hp' hq hq' ?_ ?_ ?_
    w₁ w₂ w₃ z₁ z₂ z₃ f12 f13 f21 f23 f31 f32
  · rw [r₁.deq,r₂.deq]
    linear_combination k/2*hn
  · rw [r₃.deq,h0,mul_zero,zero_div]
  · rw [e₁,e₂,e₃,gr,h0]
    unfold A center a mix
    linear_combination k*h*(1-q)/2*hn

end Make

end Iarn4.Sharp
end

/-! ## 29 · Lower -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Iarn4.Sharp
open Real Filter Topology
namespace Make
open Binary (M D F S W)
local notation "ℱ" => 𝓝[>] (0 : ℝ)
variable {h c t p q : ℝ} {n b : ℕ}


theorem bin_shape {X Y d : ℝ} (hh : |h| < ec) (hx : 0 < X) (hx' : X < 1)
    (hy : 0 < Y) (hy' : Y < 1) (hc : 0 < c) (hc' : c < C h X Y)
    (hd : d < c*(√2)^7) : ∀ᶠ e in 𝓝[<] ec, d < G 2 e / delta e^7 := by
  have l : 0 < 1-h := by linarith only [ec_lt,(abs_lt.mp hh).2]
  have r : 0 < 1+h := by linarith only [ec_lt,(abs_lt.mp hh).1]
  let a := X/(1-h)
  let b := Y/(1+h)
  have ha : 0 < a := div_pos hx l
  have hb : 0 < b := div_pos hy r
  have ea : (1-h)*a=X := mul_div_cancel₀ _ l.ne'
  have eb : (1+h)*b=Y := mul_div_cancel₀ _ r.ne'
  obtain ⟨i,si,mi,zi⟩ := binary_profile (s:=a) (h:=h)
    (by linarith only [ea,hx']) (by linarith only [ea,hx',ha])
  obtain ⟨j,sj,mj,zj⟩ := binary_profile (s:=-b) (h:=h)
    (by linarith only [eb,hy',hb]) (by linarith only [eb,hy'])
  obtain ⟨m,sm,mm,zm⟩ := binary_profile (s:=0) (h:=h) (by simp) (by simp)
  have mi := mi.trans (min_eq_left (by linarith only [ha]))
  have mj := mj.trans (min_eq_right (by linarith only [hb]))
  have fi : fee i c = c/(1-X) := by unfold fee; rw [mi]; congr 1; linarith only [ea]
  have fj : fee j c = c/(1-Y) := by unfold fee; rw [mj]; congr 1; linarith only [eb]
  have fm : fee m c = c := by unfold fee; rw [mm]; norm_num
  let Z := (1-h)*Y+(1+h)*X
  have hz : 0 < Z := add_pos (mul_pos l hy) (mul_pos r hx)
  let p := (1-h)*Y/Z
  have p0 : 0 < p := div_pos (mul_pos l hy) hz
  have eqp : 1-p=(1+h)*X/Z := by unfold p; field_simp; unfold Z; ring
  have p1 : p < 1 := sub_pos.mp (eqp.symm ▸ (show 0 < (1+h)*X/Z from div_pos (mul_pos r hx) hz))
  have neut : p*a+(1-p)*(-b)=0 := by
    rw [eqp]
    unfold p
    field_simp
    linear_combination Y*ea-X*eb
  have avg : p*fee i c+(1-p)*fee j c=c*J h X Y := by
    rw [fi,fj,eqp]
    unfold p J Z
    ring
  have width : m.z 0-(p*i.z 0+(1-p)*j.z 0)=X*Y/8 := by
    have eq : (1-h^2)*a*b=X*Y := by rw [← ea,← eb]; ring
    rw [zi,zj,zm]
    linear_combination eq/8 + ((1-h^2)*(a-b)-2*h)/8 * neut
  have jp := J_pos hh.le hx hx' hy hy'
  let u := √(J h X Y)
  have up : 0 < u := sqrt_pos.mpr jp
  have sq : u^2=J h X Y := sq_sqrt jp.le
  let q := u/(1+u)
  have q0 : 0 < q := by unfold q; positivity
  have q1 : q < 1 := (div_lt_one (by positivity)).mpr (by linarith only [])
  have eq1 : 1-q=1/(1+u) := by unfold q; field_simp; ring
  have eq2 : q*(X*Y/8)=u*((1-q)*(X*Y/8)) := by rw [eq1]; unfold q; ring
  have hd' : 2*B*c < ((1-q)*(X*Y/8))^2 := by
    have bp := B_pos
    change c < (X*Y)^2/(128*B*(1+u)^2) at hc'
    rw [lt_div_iff₀ (by positivity)] at hc'
    rw [eq1, mul_pow, div_pow, one_pow]
    field_simp
    linarith only [hc']
  refine realize i j m hh (by norm_num) hc p0 p1 q0 q1 (si.symm ▸ ha)
    (by rw [si,sj]; exact neut) sm ?_ ?_ hd
  · rw [width,avg,eq2,mul_pow u,sq]
    linarith only [mul_lt_mul_of_pos_left hd' jp]
  · rwa [width,fm]

theorem lower_two {d : ℝ} (hd : d < Cbin) :
    ∀ᶠ e in 𝓝[<] ec, d < G 2 e / delta e^7 := by
  have hp : 0 < (√2)^7 := by positivity
  have h : d/(√2)^7 < Cstar := (div_lt_iff₀ hp).mpr (by rw [mul_comm];exact hd)
  obtain ⟨z,⟨h,X,Y,sh,rfl⟩,hz⟩ := exists_lt_of_lt_csSup
    (show values.Nonempty from ⟨C 0 (1/2) (1/2),0,1/2,1/2,
      by unfold Shape; rw [abs_zero]; exact ⟨ec_pos,by norm_num⟩,rfl⟩) h
  obtain ⟨c,lo,hi⟩ := exists_between (max_lt (C_pos sh) hz)
  obtain ⟨hh,hx,hx',hy,hy'⟩ := sh
  exact bin_shape hh hx hx' hy hy' (lt_of_le_of_lt (le_max_left _ _) lo) hi
    ((div_lt_iff₀ hp).mp (lt_of_le_of_lt (le_max_right _ _) lo))

theorem lower_three {d : ℝ} (hd : d < Ctri) :
    ∀ᶠ e in 𝓝[<] ec, d < G 3 e / delta e^3 := by
  have bp := B_pos
  have sp : 0 < (√2)^3 := by positivity
  have h : d/(√2)^3 < 1/(128*B) := by
    rw [div_lt_div_iff₀ sp (by positivity)]
    have eq : ec*B=(√2)^3 := by
      unfold ec B
      linear_combination (2-√2)*sqrt2sq
    unfold Ctri at hd
    linarith only [eq,mul_lt_mul_of_pos_right hd bp]
  obtain ⟨c,lo,hi⟩ := exists_between (max_lt (show 0 < 1/(128*B) by positivity) h)
  obtain ⟨cp,cd⟩ := max_lt_iff.mp lo
  rw [lt_div_iff₀ (by positivity)] at hi
  obtain ⟨ε,hp,he⟩ := exists_between (sub_pos.mpr hi)
  have he' : ε < 1 := by linarith only [he,mul_pos cp bp]
  have ha : |ε| < 1 := by rwa [abs_of_pos hp]
  obtain ⟨i,si,mi,zi⟩ := ternary_profile ha
  obtain ⟨j,sj,mj,zj⟩ := ternary_profile (s:=-ε) (by rwa [abs_neg])
  obtain ⟨m,sm,mm,zm⟩ := center_profile
  refine realize (p:=1/2) (q:=1/3) i j m (by rw [abs_zero]; exact ec_pos)
    (by decide) cp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rwa [si]) (by rw [si,sj];ring) sm ?_ ?_ ((div_lt_iff₀ sp).mp cd)
  · unfold fee
    rw [zi,zj,zm,mi,mj,abs_neg,abs_of_pos hp]
    have hε := sub_pos.mpr he'
    field_simp
    linarith only [he]
  · unfold fee
    rw [mm,zi,zj,zm]
    field_simp
    linarith only [hi]

end Make

end Iarn4.Sharp
end

/-! ## 30 · Theorems -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Iarn4.Sharp
open Real Filter Topology

theorem Cbin_pos : 0 < Cbin := mul_pos (by positivity) Cstar_pos
theorem Ctri_pos : 0 < Ctri := div_pos ec_pos (by norm_num)

/-- Uniform in finite alphabet size, even if the size is allowed to grow. -/
theorem upper_all {c : ℝ} (hc : Ctri < c) :
    ∀ᶠ e in 𝓝[<] ec, ∀ n : ℕ, G n e / delta e^3 < c := by
  obtain ⟨b,hl,hh⟩ := exists_between hc
  filter_upwards [envelope hl, (eventually_gt_nhds ec_pos).filter_mono nhdsWithin_le_nhds,
    show ∀ᶠ e in 𝓝[<] ec, e < ec from self_mem_nhdsWithin] with e est he he' n
  have pos := pow_pos (delta_pos he') 3
  exact lt_of_le_of_lt ((div_le_iff₀ pos).mpr
    (general_bound he he' (mul_pos (Ctri_pos.trans hl) pos).le est n)) hh

/-- One ternary family suffices for the lower comparison at each sufficiently near energy. -/
theorem lower_all {c : ℝ} (hc : c < Ctri) :
    ∀ᶠ e in 𝓝[<] ec, ∀ n : ℕ, 3 ≤ n → c < G n e / delta e^3 := by
  filter_upwards [Make.lower_three hc, Make.lower_three Ctri_pos,
    (eventually_gt_nhds ec_pos).filter_mono nhdsWithin_le_nhds,
    show ∀ᶠ e in 𝓝[<] ec, e < ec from self_mem_nhdsWithin] with e h h' he he' n hn
  have pos := pow_pos (delta_pos he') 3
  have gpos := (lt_div_iff₀ pos).mp h'
  rw [zero_mul] at gpos
  exact lt_of_lt_of_le h (div_le_div_of_nonneg_right (pad_three he he' hn gpos) pos.le)

/-- Sharp binary law with an exact variational coefficient. -/
theorem binary_law : Law 2 7 Cbin :=
  tendsto_order.mpr ⟨fun _ h => Make.lower_two h,fun _ h => upper_two h⟩

/-- Sharp cubic law with a fixed or varying finite alphabet of size at least three. -/
theorem varying_law {N : ℝ → ℕ} (h : ∀ᶠ e in 𝓝[<] ec, 3 ≤ N e) :
    Tendsto (fun e => G (N e) e / delta e ^ 3) (𝓝[<] ec) (𝓝 Ctri) := by
  apply tendsto_order.mpr
  constructor
  · intro d hd
    filter_upwards [lower_all hd,h] with e he hn using he _ hn
  · intro d hd
    filter_upwards [upper_all hd] with e he using he _

theorem cubic_law {n : ℕ} (hn : 3 ≤ n) : Law n 3 Ctri :=
  varying_law (N:=fun _ => n) (Eventually.of_forall fun _ => hn)

/-- The two ratios have finite strictly positive limits. -/
theorem sharp_asymptotics :
    0 < Cbin ∧ 0 < Ctri ∧ Law 2 7 Cbin ∧ ∀ n : ℕ, 3 ≤ n → Law n 3 Ctri :=
  ⟨Cbin_pos,Ctri_pos,binary_law,fun _ hn => cubic_law hn⟩


end Iarn4.Sharp
end
