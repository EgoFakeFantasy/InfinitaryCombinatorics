import InfinitaryCombinatorics.PCF.Sh805.OrdinaryGapTransfer
import InfinitaryCombinatorics.PCF.Sh805.OwnerLaws
import InfinitaryCombinatorics.PCF.Sh805.PacketGateClub

/-!
# Cross-thinning a countable family of two-way tail tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

/-- Intervals of any prescribed finite length, arbitrarily far out. -/
def ThickAxis (M : Set ℕ) : Prop :=
  ∀ k : ℕ, ∃ b ≥ k, ∀ r ≤ k, b+r ∈ M

/-- Neither of the two section-wise limits alone says anything about
a fast diagonal. Restrict *both* axes. On the resulting thick mesh
each test has one threshold valid on the whole rectangle. -/
theorem thick_cross_thinning (P : ℕ → ℕ → ℕ → Prop)
    (h : ∀ q, ∃ b, ∀ x ≥ b, ∃ d, ∀ y ≥ d, P q x y ∧ P q y x) :
    ∃ M N, ThickAxis M ∧ ThickAxis N ∧
      ∀ q, ∃ a, ∀ x ∈ M, a ≤ x → ∀ y ∈ N, a ≤ y → P q x y := by
  classical
  choose b hb using h
  have hh (q x) : ∃ d, b q ≤ x → ∀ y ≥ d, P q x y ∧ P q y x := by
    by_cases hx : b q ≤ x
    · obtain ⟨d,hd⟩ := hb q x hx
      exact ⟨d,fun _ => hd⟩
    exact ⟨0,fun h' => (hx h').elim⟩
  choose f hf using hh
  let F (t : ℕ) := max t ((Finset.range (t+1)).sup
    (fun q => (Finset.range (t+1)).sup (f q))) + 1
  have hF (t) : t < F t := Nat.lt_succ_of_le (le_max_left _ _)
  have hf' {q x t : ℕ} (hq : q ≤ t) (hx : x ≤ t) : f q x < F t := by
    apply Nat.lt_succ_of_le
    refine le_trans ?_ (le_max_right _ _)
    exact le_trans (Finset.le_sup (f := f q) (Finset.mem_range.mpr (Nat.lt_succ_of_le hx)))
      (Finset.le_sup (f := fun q => (Finset.range (t+1)).sup (f q))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hq)))
  let s : ℕ → ℕ := Nat.rec 0 fun i u => F (u + i)
  have hs (j) : s (j+1) = F (s j+j) := rfl
  have hsm : StrictMono s := strictMono_nat_of_lt_succ fun j =>
    lt_of_le_of_lt (Nat.le_add_right _ _) ((hF _).trans_eq (hs j).symm)
  let X (r : ℕ) := {x | ∃ i : ℕ, s (2*i+r) ≤ x ∧ x ≤ s (2*i+r)+(2*i+r)}
  have ht (r) : ThickAxis (X r) := by
    intro k
    refine ⟨s (2*k+r),le_trans (by omega : k ≤ 2*k+r) (hsm.id_le _),?_⟩
    intro z hz
    exact ⟨k,Nat.le_add_right _ _,Nat.add_le_add_left (by omega) _⟩
  refine ⟨X 0,X 1,ht 0,ht 1,fun q => ⟨max q (b q),?_⟩⟩
  have hv {x y i j : ℕ} (hxy : i < j) (hl : max q (b q) ≤ x)
      (hx : x ≤ s i+i) (hy : s j ≤ y) : P q x y ∧ P q y x := by
    have hxy' := hf' ((le_of_max_le_left hl).trans hx) hx
    exact hf _ _ (le_of_max_le_right hl) _
      (hxy'.le.trans ((hs i).symm.le.trans ((hsm.monotone hxy).trans hy)))
  rintro x ⟨i,hi,hi'⟩ hx y ⟨j,hj,hj'⟩ hy
  rcases lt_or_gt_of_ne (by omega : 2*i+0 ≠ 2*j+1) with hlt|hlt
  · exact (hv hlt hx hi' hj).1
  exact (hv hlt hy hj' hi).2

end InfinitaryCombinatorics.PCF

/-!
# A single stripe ideal on the original positive entries
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}
  {M N : Set ℕ} {d m : ℕ} {W : Ideal (Point δ × ℕ)}

/-- The two axes are subsets of the *original* station and height
indices. Small means confined, on this mesh, to the union of one
bounded station stripe and one bounded height stripe. -/
def gapRectangle (e : ℕ → Point δ) (a : ℕ) (M N : Set ℕ) : Ideal (Point δ × ℕ) where
  Small P := ∃ b : ℕ, ∀ x ∈ M, b ≤ x → ∀ y ∈ N, b ≤ y → ¬ P (e x,a+y+1)
  empty_small := ⟨0,fun _ _ _ _ _ _ h => h⟩
  subset_small := by
    rintro _ _ ⟨b,h⟩ h'
    exact ⟨b,fun _ hx hl _ hy hr he => h _ hx hl _ hy hr (h' _ he)⟩
  union_small := by
    rintro _ _ ⟨b,h⟩ ⟨d,h'⟩
    exact ⟨max b d,fun _ hx hl _ hy hr he => he.elim
      (h _ hx (le_of_max_le_left hl) _ hy (le_of_max_le_left hr))
      (h' _ hx (le_of_max_le_right hl) _ hy (le_of_max_le_right hr))⟩

theorem gapRectangle.proper (e : ℕ → Point δ) (a : ℕ)
    (hM : ThickAxis M) (hN : ThickAxis N) :
    (gapRectangle e a M N).IsProper := by
  rintro ⟨b,h⟩
  obtain ⟨x,hx,hm⟩ := hM b
  obtain ⟨y,hy,hn⟩ := hN b
  exact h _ (hm 0 (Nat.zero_le _)) hx _ (hn 0 (Nat.zero_le _)) hy trivial

theorem gapRectangle.eventual {P : Point δ × ℕ → Prop}
    (h : ∃ b : ℕ, ∀ x ∈ M, b ≤ x → ∀ y ∈ N, b ≤ y → P (e x,a+y+1)) :
    (gapRectangle e a M N).Eventually P := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun _ hx hl _ hy hr hh => hh (hb _ hx hl _ hy hr)⟩

end InfinitaryCombinatorics.PCF

/-!
# Actual one-dimensional tests on a single first-gap ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}
  {M N : Set ℕ} {d m : ℕ} {W : Ideal (Point δ × ℕ)}

theorem FirstGapLadder.slot_screen (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (n : ℕ) :
    (∃ b, ∀ x ≥ b, (e x,aboveSlot a n (e x)) ∈ G (c n)) ∧
    ∀ ν < c n, ∃ b, ∀ x ≥ b, (e x,aboveSlot a n (e x)) ∉ G ν := by
  let r (j : Point δ) := (j,aboveSlot a n j)
  have hz : ((Ideal.finiteSet ℕ).pushforward e).IsProper :=
    Ideal.finiteSet_isProper.pushforward _
  have hh := (h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size)
    (fun j => (h.size j.1).trans (base_lt_horizontalRow k _ _)) hz r).mp (p.actual n)
  exact ⟨ladder_test_tail hh.1,fun ν hν => ladder_test_tail (hh.2 ν hν)⟩

/-- A fixed station floor, obtained before the ladder is extracted,
is used for the upper screen. Neither iterated limit would suffice. -/
theorem FirstGapLadder.upper_screen (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hs : TracePlateau k μ G S d) (M N : Set ℕ) :
    (gapRectangle e a M N).Eventually (· ∈ (G (c 0))) := by
  obtain ⟨b,hb⟩ := (p.slot_screen h 0).1
  refine gapRectangle.eventual ⟨max b d,fun x _ hx y _ hy => ?_⟩
  exact h.system.transitive _ (e x,0) (hb x (le_of_max_le_left hx))
    (hs.tail _ (p.sites x).1 _ ((le_of_max_le_right hy).trans (Nat.le_add_left _ _)))

end InfinitaryCombinatorics.PCF

/-!
# Every low label passes the two section tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}
  {M N : Set ℕ} {d m : ℕ} {W : Ideal (Point δ × ℕ)}

/-- Late height, then late station: this is a true-row argument,
not a comparison between different ultraproducts. -/
theorem FirstGapLadder.height_first (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hv : ν < omegaStep (k t)) :
    ∃ b, ∀ y ≥ b, ∃ r, ∀ x ≥ r, (e x,a+y+1) ∉ G ν := by
  obtain ⟨b,hb⟩ := uniform_finStep_cross ν
  refine ⟨b,fun y hy => ?_⟩
  have hν := (hb _ (hy.trans (Nat.le_add_left y a)) _ hv).trans_le (p.lower y)
  exact (p.slot_screen h (y+1)).2 ν hν

/-- Late station, then late height: this uses the original vertical
pp equality at that very station. Its threshold may depend on it. -/
theorem FirstGapLadder.station_first (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hv : ν < c 0) :
    ∃ b, ∀ x ≥ b, ∃ r, ∀ y ≥ r, (e x,a+y+1) ∉ G ν := by
  obtain ⟨b,hb⟩ := (p.slot_screen h 0).2 _ hv
  refine ⟨b,fun x hx => ?_⟩
  obtain ⟨d,hd⟩ := h.system.block_agreement h.aleph h.size h.vertical ν (e x)
  exact ⟨d,fun y hy he => hb _ hx
    ((hd (e x) rfl _ (hy.trans (Nat.le_add_left _ _))).mp he)⟩

theorem FirstGapLadder.axes (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (ν : Cardinal.{u}) :
    ∃ b, ∀ x ≥ b, ∃ r, ∀ y ≥ r,
      (ν < omegaStep (k t) → (e x,a+y+1) ∉ G ν) ∧
      (ν < omegaStep (k t) → (e y,a+x+1) ∉ G ν) := by
  by_cases hv : ν < omegaStep (k t)
  · have hv' : ν < c 0 := (hv.trans (Order.lt_succ _)).trans_le p.large
    obtain ⟨d,hd⟩ := p.station_first h hv'
    obtain ⟨b,hb⟩ := p.height_first h hv
    refine ⟨max d b,fun x hx => ?_⟩
    obtain ⟨u,hu⟩ := hd x (le_of_max_le_left hx)
    obtain ⟨v,hv⟩ := hb x (le_of_max_le_right hx)
    exact ⟨max u v,fun y hy => ⟨fun _ => hu _ (le_of_max_le_left hy),
      fun _ => hv _ (le_of_max_le_right hy)⟩⟩
  exact ⟨0,fun _ _ => ⟨0,fun _ _ => ⟨fun h' => (hv h').elim,fun h' => (hv h').elim⟩⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# One stripe bound per test after independently thinning both axes
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}
  {M N : Set ℕ} {d m : ℕ} {W : Ideal (Point δ × ℕ)}

/-- The screen includes a freely chosen list of additional labels.
Only the actual generator tests are imposed. -/
structure GapScreenMesh (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (i t : Point δ) (a : ℕ) (e : ℕ → Point δ) (τ : Cardinal.{u})
    (l : ℕ → Cardinal.{u}) (M N : Set ℕ) : Prop where
  stations : ThickAxis M
  heights : ThickAxis N
  upper : (gapRectangle e a M N).Eventually (· ∈ (G τ))
  lower : ∀ ν < omegaStep (k t), (ν ∈ range (squareCode (k i)) ∨ ν ∈ range l) →
    (gapRectangle e a M N).Eventually fun x => x ∉ G ν

/-- The output is for all escaping laws on this *new* grid. Neither
axis is claimed to be large for a previously fixed ultrafilter. -/
theorem FirstGapLadder.mesh (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hs : TracePlateau k μ G S d) (l : ℕ → Cardinal.{u}) :
    ∃ M N, GapScreenMesh k G i t a e (c 0) l M N := by
  let v (q : ℕ) := if q % 2 = 0 then squareCode (k i) (q / 2) else l (q / 2)
  have hv (ν : Cardinal.{u}) (hn : ν ∈ range (squareCode (k i)) ∨ ν ∈ range l) :
      ∃ q, v q = ν := by
    rcases hn with ⟨q,rfl⟩|⟨q,rfl⟩
    · exact ⟨2*q,by simp [v]⟩
    exact ⟨2*q+1,by simp only [v,show (2*q+1)%2 ≠ 0 by omega,if_false,
      show (2*q+1)/2 = q by omega]⟩
  let P (q x y : ℕ) := v q < omegaStep (k t) → (e x,a+y+1) ∉ G (v q)
  obtain ⟨M,N,hM,hN,hp⟩ := thick_cross_thinning P fun q => p.axes h (v q)
  refine ⟨M,N,hM,hN,p.upper_screen h hs M N,?_⟩
  intro ν hν hn
  obtain ⟨q,rfl⟩ := hv ν hn
  obtain ⟨b,hb⟩ := hp q
  exact gapRectangle.eventual ⟨b,fun _ hx hxl _ hy hyl => hb _ hx hxl _ hy hyl hν⟩

end InfinitaryCombinatorics.PCF

/-!
# Reading the full two-axis ideal and every ultrafilter above it
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}
  {M N : Set ℕ} {d m : ℕ} {W : Ideal (Point δ × ℕ)}

theorem FirstGapLadder.escaping (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hW : W.IsUltrafilterDual) (he : (gapRectangle e a M N).Le W)
    (ht : HasTrueCofinality (frame (rowArray k) W) (length ν)) : k i < ν := by
  have hr := rowArray_regular h.aleph
  have hp := rowArray_progressive h.aleph h.size
  have hv := true_length_regular hr hW.isProper ht
  obtain ⟨U,hU,_⟩ := p.toStationRowLadder.read (n := 0) (m := 0) (fun _ => rfl)
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) hU.strict_limit)
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large i)
  by_contra! hn
  have hl' := hn.lt_of_ne (fun h' => hs.not_isRegular (h' ▸ hv))
  obtain ⟨j,hj,hj'⟩ := h.continuous i hl _ hl'
  obtain ⟨b,hb⟩ := ladder_test_tail (p.finalSeg _ hj)
  have hh : W.Eventually fun z => ν < rowArray k z := by
    apply he
    exact gapRectangle.eventual ⟨b,fun x _ hx y _ _ =>
      hj'.trans ((h.strict (hb _ hx)).trans (base_lt_horizontalRow k _ _))⟩
  have hm := ultra_generator hr hp (h.system.generates ν) hW ht
  exact hm (W.subset_small hh fun _ hz hn => hn.not_ge ((h.system.generates ν).le hr hz))

variable {l : ℕ → Cardinal.{u}}

theorem GapScreenMesh.bounds (z : GapScreenMesh k G i t a e (c 0) l M N)
    (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hW : W.IsUltrafilterDual) (he : (gapRectangle e a M N).Le W)
    (ht : HasTrueCofinality (frame (rowArray k) W) (length ν)) :
    ν ≤ c 0 ∧ (omegaStep (k t) < ν ∨ omegaSquareStep (k i) < ν ∧ ν ∉ range l) := by
  have hr := rowArray_regular h.aleph
  have hp := rowArray_progressive h.aleph h.size
  have hv := true_length_regular hr hW.isProper ht
  refine ⟨h.system.tcf_le_of_mem hW ht (he _ z.upper),?_⟩
  rcases lt_or_ge (omegaStep (k t)) ν with hl|hl
  · exact Or.inl hl
  have hl' := hl.lt_of_ne (fun h' => (omegaStep_singular (h.aleph t)).not_isRegular (h' ▸ hv))
  have hm := ultra_generator hr hp (h.system.generates ν) hW ht
  have hn : ¬ (ν ∈ range (squareCode (k i)) ∨ ν ∈ range l) := fun hx =>
    hm (W.subset_small (he _ (z.lower ν hl' hx))
      (fun _ hx' hn' => hn' hx'))
  exact Or.inr ⟨lt_of_not_ge (fun h' => hn (Or.inl (show ∃ n, squareCode (k i) n = ν by
    obtain ⟨n,hn⟩ := squareCode_of_regular (h.aleph i) hv (p.escaping h hW he ht) h'
    exact ⟨n,hn.symm⟩))),fun h' => hn (Or.inr h')⟩

end InfinitaryCombinatorics.PCF

/-!
# Thick rectangles over arbitrary stationary source sets in Sh:805, Theorem 2.7
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}
  {M N : Set ℕ} {d m : ℕ} {W : Ideal (Point δ × ℕ)}

/-- A new mesh can be chosen after the additional countable screen.
The lower bound is sharp throughout the square; at the first possible
terminal value the whole stripe ideal itself has the stated scale. -/
def GapMeshTransfer (k : Point δ → Cardinal.{u}) (i t : Point δ)
    (a : ℕ) (e : ℕ → Point δ) (τ : Cardinal.{u}) : Prop :=
  ∀ l : ℕ → Cardinal.{u}, ∃ M N, ThickAxis M ∧ ThickAxis N ∧
    (∀ W : Ideal (Point δ × ℕ), W.IsUltrafilterDual → (gapRectangle e a M N).Le W →
      ∀ ν, HasTrueCofinality (frame (rowArray k) W) (length ν) →
      ν ≤ τ ∧ (omegaStep (k t) < ν ∨ omegaSquareStep (k i) < ν ∧ ν ∉ range l)) ∧
    (τ = horizontalRow k 0 t →
      (∀ ν : Cardinal.{u}, ν.IsRegular → omegaSquareStep (k i) < ν →
        ν < omegaStep (k t) → ν ∈ range l) →
      HasTrueCofinality (frame (rowArray k) (gapRectangle e a M N)) (length τ))

theorem FirstGapLadder.thick_transfer (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hs : TracePlateau k μ G S d) :
    GapMeshTransfer k i t a e (c 0) := by
  intro l
  obtain ⟨M,N,z⟩ := p.mesh h hs l
  refine ⟨M,N,z.stations,z.heights,fun _ hU he _ ht => z.bounds p h hU he ht,?_⟩
  intro ht hl
  have hr := rowArray_regular h.aleph
  apply tcf_of_all_extensions hr (rowArray_progressive h.aleph h.size)
    (gapRectangle.proper _ _ z.stations z.heights)
  intro W hW he
  obtain ⟨ν,hv,hν⟩ := ultra_tcf_indexed hr hW
  obtain ⟨hu,hd⟩ := z.bounds p h hW he hν
  have heq : ν = c 0 := by
    apply hu.eq_of_not_lt
    intro hlt
    have hs' : ν ≤ omegaStep (k t) := Order.lt_succ_iff.mp (hlt.trans_eq ht)
    have hl' := hs'.lt_of_ne (fun h' =>
      (omegaStep_singular (h.aleph t)).not_isRegular (h' ▸ hv))
    exact hd.elim (fun hn => hn.not_ge hs') (fun hh => hh.2 (hl _ hv hh.1 hl'))
  exact heq ▸ hν

theorem FiniteRowClub.stationary_thick_transfer (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c, horizontalRow k 0 t < μ ∧ FirstGapLadder k μ S i t a e c ∧
          GapMeshTransfer k i t a e (c 0)} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨T,ht,d,hs⟩ := hf.trace_plateau hd hu hk hg hc hw h.system hS
  obtain ⟨a,ha⟩ := hf.stationary_first_gap hm hd hu hk hb hg hc he hw hbad hs.stationary
  refine ⟨a,PcfProject.stationary_mono ?_ ha⟩
  rintro i ⟨hi,hi',hik,hcf,t,e,c,hl,p⟩
  refine ⟨strictLimitPoints_mono ht hi,hi',hik,hcf,t,e,c,hl,?_,p.thick_transfer h hs⟩
  exact ⟨p.toStrictBlockLadder.monotone ht,p.later,p.first,p.address,p.lower,p.large⟩

end InfinitaryCombinatorics.PCF
