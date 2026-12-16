import InfinitaryCombinatorics.PCF.Sh805.FirstGapRigidity

/-!
# Two full wedges on the same unthinned ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

def fastHeights (a : ℕ) (j : Point δ) (n : ℕ) : Point δ × ℕ := (j,a+n+1)

noncomputable section

def fastStations (e : ℕ → Point δ) (a : ℕ)
    (j : Point δ) (n : ℕ) : Point δ × ℕ := (e n,a+Function.invFun e j+1)

def slopeIdeal (e : ℕ → Point δ) (r : Point δ → ℕ → Point δ × ℕ)
    (D : ℕ → ℕ) : Ideal (Point δ × ℕ) :=
  heightSlab ((Ideal.finiteSet ℕ).pushforward e) r (D ∘ Function.invFun e)

end

/-- Above the first graph, station x is late and height y is at least D x.
Below the other one the roles are reversed. There is no assertion on the middle band. -/
def SeparatedSlopes (k : Point δ → Cardinal.{u}) (e : ℕ → Point δ) (a : ℕ)
    (τ ν : Cardinal.{u}) : Prop :=
  ∃ D : ℕ → ℕ, StrictMono D ∧ (∀ x, x < D x) ∧
    HasTrueCofinality (frame (rowArray k) (slopeIdeal e (fastHeights a) D)) (length τ) ∧
    HasTrueCofinality (frame (rowArray k) (slopeIdeal e (fastStations e a) D)) (length ν)

theorem slopeIdeal.small {T : Set (Point δ × ℕ)} (he : Function.Injective e) :
    (slopeIdeal e r D).Small (· ∈ T) ↔ ∃ b, ∀ x ≥ b, ∀ y ≥ D x, r (e x) y ∉ T := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := ladder_test_tail
      (show ((Ideal.finiteSet ℕ).pushforward e).Eventually
        (fun j => ∀ y ≥ D (Function.invFun e j), r j y ∉ T) from h)
    exact ⟨b,fun x hx => by simpa only [Function.leftInverse_invFun he x] using hb x hx⟩
  rintro ⟨b,hb⟩
  apply slope_tail (P := fun j => ∀ y ≥ D (Function.invFun e j), r j y ∉ T)
  exact ⟨b,fun x hx => by simpa only [Function.leftInverse_invFun he x] using hb x hx⟩

theorem slope_extension {X : Type u} {J K : Ideal X} {b : X → Cardinal.{u}}
    (hr : ∀ x, (b x).IsRegular) (hj : J.IsProper) (hk : K.IsProper) (hl : J.Le K)
    (ht : HasTrueCofinality (frame b J) (length τ)) :
    HasTrueCofinality (frame b K) (length τ) := by
  have hc := true_length_regular hr hj ht
  obtain ⟨f,hf,hco⟩ := (tcf_iff_strict_sequence hr hj hc).mp ht
  apply (tcf_iff_strict_sequence hr hk hc).mpr
  refine ⟨f,fun x y hxy => hl _ (hf hxy),fun g => ?_⟩
  obtain ⟨x,hx⟩ := hco g
  exact ⟨x,hl _ hx⟩

end InfinitaryCombinatorics.PCF

/-!
# All old-law graphs in either wedge read the prescribed value
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

variable {g : Point δ → ℕ}

theorem slopeIdeal.station_graph (hi : Function.Injective e)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le U)
    (hs : HeightDiverges U g)
    (hg : U.Eventually fun j => D (g j) ≤ Function.invFun e j) :
    (slopeIdeal e (fastStations e a) D).Le (heightLaw U (fastHeights a) g) := by
  intro T ht
  obtain ⟨b,hb⟩ := (slopeIdeal.small (T := setOf T) hi).mp ht
  have hj : U.Eventually fun j => e (Function.invFun e j) = j :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall fun x =>
      congrArg e (Function.leftInverse_invFun hi x))
  have hn : U.Eventually fun j => ¬ T (fastHeights a j (g j)) := by
    apply U.eventually_mono (U.eventually_and hj (U.eventually_and (hs b) hg))
    rintro j ⟨hj,hb',hh⟩
    have h := hb (g j) hb'.le (Function.invFun e j) hh
    simpa only [fastStations,Function.leftInverse_invFun hi (g j),hj,fastHeights] using h
  exact U.subset_small hn fun _ hx hh => hh hx

theorem slopeIdeal.read {ρ : Cardinal.{u}} (h : CutRowData k μ G C)
    (hu : U.IsUltrafilterDual)
    (hl : (slopeIdeal e r D).Le (heightLaw U (fastHeights a) g))
    (ht : HasTrueCofinality (frame (rowArray k) (slopeIdeal e r D)) (length ρ)) :
    HasTrueCofinality (frame (fun j => finStep (k j) (a+g j+1)) U) (length ρ) := by
  apply (raw_height_iff h.aleph h.size hu (fun j => a+g j) ρ).mp
  exact slope_extension (rowArray_regular h.aleph)
    (heightSlab.proper (Ideal.finiteSet_isProper.pushforward _))
    (hu.isProper.pushforward _) hl ht

/-- Neither graph restriction thins the original station law. -/
theorem SeparatedSlopes.graphs (hp : SeparatedSlopes k e a τ ν)
    (h : CutRowData k μ G C) (hi : Function.Injective e) :
    ∃ D : ℕ → ℕ, StrictMono D ∧ (∀ x, x < D x) ∧
      ∀ U : Ideal (Point δ), U.IsUltrafilterDual →
        ((Ideal.finiteSet ℕ).pushforward e).Le U → ∀ g : Point δ → ℕ,
        ((U.Eventually fun j => D (Function.invFun e j) ≤ g j) →
          HasTrueCofinality (frame (fun j => finStep (k j) (a+g j+1)) U) (length τ)) ∧
        (HeightDiverges U g → (U.Eventually fun j => D (g j) ≤ Function.invFun e j) →
          HasTrueCofinality (frame (fun j => finStep (k j) (a+g j+1)) U) (length ν)) := by
  obtain ⟨F,hF,hx,hf,hs⟩ := hp
  refine ⟨F,hF,hx,fun W hw he g => ⟨fun hg => ?_,fun hd hg => ?_⟩⟩
  · exact slopeIdeal.read h hw (heightSlab.graph he hg) hf
  exact slopeIdeal.read h hw (slopeIdeal.station_graph hi he hd hg) hs

end InfinitaryCombinatorics.PCF

/-!
# Both orientations use the actual station and height grid
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

def SlopeSite (e : ℕ → Point δ) (a : ℕ) (r : Point δ → ℕ → Point δ × ℕ) : Prop :=
  ∀ x y, r (e x) y = (e x,a+y+1) ∨ r (e x) y = (e y,a+x+1)

theorem SlopeSite.fast : SlopeSite e a (fastHeights a) :=
  fun _ _ => Or.inl rfl

theorem SlopeSite.slow (hi : Function.Injective e) : SlopeSite e a (fastStations e a) :=
  fun x _ => Or.inr (by rw [fastStations,Function.leftInverse_invFun hi x])

theorem SlopeSite.thin (hs : SlopeSite e a r) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j =>
      ∀ n, r j n ∈ range e ×ˢ (univ : Set ℕ) := by
  apply (Ideal.finiteSet ℕ).eventually_of_forall
  intro x n
  rcases hs x n with h|h <;> rw [h] <;> exact ⟨mem_range_self _,mem_univ _⟩

/-- The inverse-index threshold forces escape in both coordinates. -/
theorem SlopeSite.rectangle {g : Point δ → ℕ} (hs : SlopeSite e a r)
    (hi : Function.Injective e) (he : ((Ideal.finiteSet ℕ).pushforward e).Le U)
    (hg : U.Eventually fun j => Function.invFun e j ≤ g j) :
    (gapRectangle e a univ univ).Le (heightLaw U r g) := by
  rintro T ⟨b,hb⟩
  have hj : U.Eventually fun j => e (Function.invFun e j) = j ∧ b ≤ Function.invFun e j := by
    apply he
    exact slope_tail ⟨b,fun x hx => by rw [Function.leftInverse_invFun hi x]; exact ⟨rfl,hx⟩⟩
  have hn : U.Eventually fun j => ¬ T (r j (g j)) := by
    apply U.eventually_mono (U.eventually_and hj hg)
    rintro j ⟨⟨hj,hx⟩,hy⟩
    have hz := hs (Function.invFun e j) (g j)
    rw [hj] at hz
    rcases hz with hz|hz
    · rw [hz]
      simpa only [hj] using hb _ (mem_univ _) hx _ (mem_univ _) (hx.trans hy)
    rw [hz]
    exact hb _ (mem_univ _) (hx.trans hy) _ (mem_univ _) hx
  exact U.subset_small hn fun _ hx hh => hh hx

end InfinitaryCombinatorics.PCF

/-!
# Cofinal actual spectra on every unthinned graph tail
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

/-- Every proposed threshold still admits escaping laws reading cofinally
many values strictly below the cut. The graph is over the original ladder
and the law extends its original cofinite image. -/
def SlopeLeak (k : Point δ → Cardinal.{u}) (e : ℕ → Point δ) (a : ℕ)
    (r : Point δ → ℕ → Point δ × ℕ) (χ : Cardinal.{u}) : Prop :=
  ∀ D : ℕ → ℕ, ∀ ξ < χ, ∃ (η : Cardinal.{u}) (V : Ideal (Point δ)) (g : Point δ → ℕ),
    ξ < η ∧ η < χ ∧ V.IsUltrafilterDual ∧ ((Ideal.finiteSet ℕ).pushforward e).Le V ∧
    (V.Eventually fun j => D (Function.invFun e j) ≤ g j) ∧
    (gapRectangle e a univ univ).Le (heightLaw V r g) ∧
    HasTrueCofinality (frame (rowArray k) (heightLaw V r g)) (length η)

theorem SlopeSite.leak (hs : SlopeSite e a r) (hi : Function.Injective e)
    {b : (Point δ → ℕ) → Cardinal.{u}} {V : (Point δ → ℕ) → Ideal (Point δ)}
    {f : (Point δ → ℕ) → Point δ → ℕ}
    (h : SlabAscent (rowArray k) r ((Ideal.finiteSet ℕ).pushforward e) G τ b V f)
    {θ : Cardinal.{u}} {v : Point θ → Point δ → ℕ}
    (hh : Factors (b ∘ v) χ) (hc : ∀ d, ∃ x, b d < b (v x)) :
    SlopeLeak k e a r χ := by
  intro F ξ hξ
  obtain ⟨x,hx⟩ := hh.tend ξ hξ
  let d (j : Point δ) := max (v x j) (max (Function.invFun e j) (F (Function.invFun e j)))
  obtain ⟨y,hy⟩ := hc d
  have hd : b (v x) ≤ b d :=
    h.monotone (((Ideal.finiteSet ℕ).pushforward e).eventually_of_forall fun _ => le_max_left _ _)
  have he : (V d).Eventually fun j =>
      max (Function.invFun e j) (F (Function.invFun e j)) ≤ f d j :=
    (V d).eventually_mono (h.high d) fun _ hj => (le_max_right _ _).trans hj
  exact ⟨b d,V d,f d,(hx x le_rfl).trans_le hd,hy.trans (hh.below y),h.ultra d,h.extendsSite d,
    (V d).eventually_mono he fun _ hj => le_of_max_le_right hj,
    hs.rectangle hi (h.extendsSite d)
      ((V d).eventually_mono he fun _ hj => le_of_max_le_left hj),h.realises d⟩

theorem SlopeLeak.above (hz : SlopeLeak k e a r χ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) (hc : ℵ₀ < χ.ord.cof) :
    k i < χ := by
  have hp : 0 < χ := by
    by_contra! hn
    rw [nonpos_iff_eq_zero.mp hn,ord_zero,Ordinal.cof_zero] at hc
    exact hc.not_ge bot_le
  obtain ⟨_,_,_,_,hl,hu,_,_,he,ht⟩ := hz (fun n => n) 0 hp
  exact (p.escaping h (hu.pushforward _) he ht).trans hl

end InfinitaryCombinatorics.PCF

/-!
# A genuine arithmetic obstruction to recovering a whole wedge
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

structure SlopeFrontier (k : Point δ → Cardinal.{u}) (i t : Point δ)
    (e : ℕ → Point δ) (a : ℕ) (r : Point δ → ℕ → Point δ × ℕ)
    (τ χ : Cardinal.{u}) : Prop where
  width : lift.{u} Invariants.boundingNumber ≤ χ.ord.cof ∧
    χ.ord.cof ≤ lift.{u} Invariants.dominatingNumber
  bound : χ ≤ τ
  gap : omegaSquareStep (k i) < χ ∧ (χ ≤ k t ∨ omegaSquareStep (k t) < χ)
  closed : ∀ ξ < χ, omegaSquareStep ξ < χ
  leak : SlopeLeak k e a r χ
  singulars : ∀ ξ < χ, ∃ ν, ξ < ν ∧ ν < χ ∧ ν.IsSingular ∧ ν.ord.cof = ℵ₀ ∧
    Represented ν ℵ₀ τ ∧ τ ≤ pseudopower ν ∧ ∀ j, ν ≠ omegaStep (k j)

theorem slope_square_closed (hc : ℵ₀ < χ.ord.cof)
    (hs : ∀ ξ < χ, ∃ ν, ξ < ν ∧ ν < χ ∧ ν.IsSingular) (ξ : Cardinal.{u}) (hξ : ξ < χ) :
    omegaSquareStep ξ < χ := by
  have hb (n : ℕ) : omegaStep^[n] ξ < χ := by
    induction n with
    | zero => exact hξ
    | succ n hn =>
      obtain ⟨ν,hl,hu,hm⟩ := hs _ hn
      rw [Function.iterate_succ_apply']
      exact (omegaStep_le hl hm).trans_lt hu
  let f (n : ULift.{u} ℕ) := omegaStep^[n.down] ξ
  have hsup : (⨆ m, f m) < χ := iSup_lt_of_lt_cof_ord
    (by simpa only [mk_uLift,mk_nat,lift_aleph0] using hc) (fun m => hb m.down)
  exact lt_of_le_of_lt (ciSup_le fun n =>
    le_ciSup (f := f) Cardinal.bddAbove_of_small (ULift.up n)) hsup

theorem SlopeSite.alternative (hs : SlopeSite e a r)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hb : SlabBasis (rowArray k) r ((Ideal.finiteSet ℕ).pushforward e) G τ) :
    (∃ d, HasTrueCofinality
      (frame (rowArray k) (heightSlab ((Ideal.finiteSet ℕ).pushforward e) r d)) (length τ)) ∨
      ∃ χ, SlopeFrontier k i t e a r τ χ := by
  rcases hb.alternatives with hgood|⟨b,V,f,z⟩
  · exact Or.inl hgood
  obtain ⟨θ,χ,_,v,hlo,hhi,hc,hχ,_,hf,hco⟩ := z.cut p.increasing.injective
  have hc' : ℵ₀ < χ.ord.cof := by
    rw [hc]
    exact lt_of_lt_of_le (by simpa using
      (lift_lt.mpr Invariants.aleph0_lt_boundingNumber :
        lift.{u} ℵ₀ < lift.{u} Invariants.boundingNumber)) hlo
  have hwide (x : Point δ × ℕ) : ℵ₀ < rowArray k x := by
    rcases x with ⟨j,_|n⟩
    · exact (h.aleph j).trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (h.aleph j).trans_lt (lt_finStep_succ _ _)
  have hT : #(range e ×ˢ (univ : Set ℕ)) ≤ ℵ₀ :=
    le_aleph0_iff_set_countable.mpr ((countable_range e).prod countable_univ)
  have hsing (ξ) (hξ : ξ < χ) := z.singulars hwide hT hs.thin hc' hχ hf hco hξ
    (univ : Set (Point δ → ℕ)) (fun d =>
      ⟨d,mem_univ _,((Ideal.finiteSet ℕ).pushforward e).eventually_of_forall fun _ => le_rfl⟩)
  have hm : ∀ ξ < χ, ∃ ν, ξ < ν ∧ ν < χ ∧ ν.IsSingular := by
    intro ξ hξ
    obtain ⟨ν,h1,h2,h3,_⟩ := hsing ξ hξ
    exact ⟨ν,h1,h2,h3⟩
  have hclose := slope_square_closed hc' hm
  have hl := hs.leak p.increasing.injective z hf hco
  refine Or.inr ⟨χ,by rw [hc]; exact ⟨hlo,hhi⟩,hχ,
    ⟨hclose _ (hl.above p h hc'),(le_or_gt χ (k t)).imp_right (hclose _)⟩,hclose,hl,?_⟩
  intro ξ hξ
  obtain ⟨ν,h1,h2,h3,h4,_,hr,hpp⟩ := hsing ξ hξ
  refine ⟨ν,h1,h2,h3,h4,hr,hpp,fun j hj => ?_⟩
  obtain ⟨η,hη,hη',_⟩ := hm ν h2
  rw [hj,h.vertical] at hpp
  rw [hj] at hη
  exact hη'.not_ge (hχ.trans (hpp.trans (Order.succ_le_of_lt hη)))

end InfinitaryCombinatorics.PCF

/-!
# Obtaining both slab bases from the actual original rows
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

/-- The high row readings are in the receiving omega block, without
requiring a single receiving address or an extra pseudopower bound. -/
def SlopeBlock (k : Point δ → Cardinal.{u}) (t : Point δ)
    (a : ℕ) (c : ℕ → Cardinal.{u}) : Prop :=
  ∃ b, ∀ n ≥ b, ∃ s, c (n+1) = finStep (k s) (a+n+1) ∧ horizontalRow k 0 s = horizontalRow k 0 t

theorem FirstGapLadder.block_of_endpoint (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (ht : horizontalRow k 0 t < μ)
    (he : c 0 = horizontalRow k 0 t ∨ GapAnchor k t a c) : SlopeBlock k t a c := by
  rcases he with h0|⟨s,_,_,b,_,hs,hb⟩
  · refine ⟨1,fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨_,s,_,hs,hv⟩ := p.same_block h.aleph h.strict ht h0 m
      exact ⟨s,hs,hv.trans h0⟩
  exact ⟨b,fun n hn => ⟨s,hb n hn,hs⟩⟩

theorem FirstGapLadder.fast_basis (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) :
    SlabBasis (rowArray k) (fastHeights a) ((Ideal.finiteSet ℕ).pushforward e) G (c 0) := by
  have hr := rowArray_regular h.aleph
  have hp := rowArray_progressive h.aleph h.size
  refine ⟨Ideal.finiteSet_isProper.pushforward _,hr,hp,h.system,
    fun V hv he => ⟨hv,hr,hp,h.system,?_,fun ν hν => ?_⟩⟩
  · apply he
    obtain ⟨b,hb⟩ := (p.slot_screen h 0).1
    refine slope_tail ⟨b,fun x hx => ?_⟩
    obtain ⟨d,hd⟩ := h.system.block_agreement h.aleph h.size h.vertical (c 0) (e x)
    exact ⟨d,fun n hn => (hd (e x) rfl _ (hn.trans (Nat.le_add_left n a))).mpr (hb x hx)⟩
  exact he _ (slope_tail (p.station_first h hν))

theorem FirstGapLadder.slow_basis (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hf : SlopeBlock k t a c) :
    SlabBasis (rowArray k) (fastStations e a) ((Ideal.finiteSet ℕ).pushforward e)
      G (horizontalRow k 0 t) := by
  have hr := rowArray_regular h.aleph
  have hp := rowArray_progressive h.aleph h.size
  refine ⟨Ideal.finiteSet_isProper.pushforward _,hr,hp,h.system,
    fun V hv he => ⟨hv,hr,hp,h.system,?_,fun ν hν => ?_⟩⟩
  · apply he
    obtain ⟨b,hb⟩ := hf
    obtain ⟨d,hd⟩ := h.system.block_agreement h.aleph h.size h.vertical (horizontalRow k 0 t) t
    refine slope_tail ⟨max b d,fun y hy => ?_⟩
    obtain ⟨s,hs,hs'⟩ := hb y (le_of_max_le_left hy)
    have hω : omegaStep (k s) = omegaStep (k t) := Order.succ_injective hs'
    have hs0 : (s,0) ∈ G (horizontalRow k 0 t) := (h.system.generates _).fiber hr hp hs'
    have hs1 := (hd s hω _ ((le_of_max_le_right hy).trans (Nat.le_add_left y a))).mpr hs0
    obtain ⟨m,hm⟩ := (p.slot_screen h (y+1)).1
    refine ⟨m,fun x hx => ?_⟩
    rw [fastStations,Function.leftInverse_invFun p.increasing.injective y]
    apply h.system.transitive _ _ hs1
    have hmem := hm x hx
    rw [hs] at hmem
    exact hmem
  apply he
  by_cases hn : ν = omegaStep (k t)
  · have hnone : ¬ Possible (rowArray k) ν :=
      fun hh => (omegaStep_singular (h.aleph t)).not_isRegular (hn ▸ hh.1)
    rw [h.system.empty _ hnone]
    exact ((Ideal.finiteSet ℕ).pushforward e).eventually_of_forall fun _ => ⟨0,fun _ _ hh => hh⟩
  obtain ⟨b,hb⟩ := p.height_first h ((Order.lt_succ_iff.mp hν).lt_of_ne hn)
  refine slope_tail ⟨b,fun x hx => ?_⟩
  simpa only [fastStations,Function.leftInverse_invFun p.increasing.injective x] using hb x hx

end InfinitaryCombinatorics.PCF

/-!
# One increasing threshold for both alternatives
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

theorem slope_majorant (u v : ℕ → ℕ) :
    ∃ F : ℕ → ℕ, StrictMono F ∧ (∀ x, x < F x) ∧ (∀ x, u x ≤ F x) ∧ ∀ x, v x ≤ F x := by
  let d (x : ℕ) := (Finset.range (x+1)).sup fun n => max (u n) (v n)
  have hm : Monotone d := fun _ _ h => Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))
  have hx (x : ℕ) : max (u x) (v x) ≤ d x :=
    Finset.le_sup (f := fun n => max (u n) (v n)) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  refine ⟨fun x => d x+x+1,fun x y h => ?_,fun x => ?_,fun x => ?_,fun x => ?_⟩
  all_goals dsimp only
  · have h' := hm h.le
    omega
  · omega
  · have hu := le_of_max_le_left (hx x)
    omega
  have hv := le_of_max_le_right (hx x)
  omega

theorem slopeIdeal.cutoff {d : Point δ → ℕ} (h : CutRowData k μ G C)
    (hi : Function.Injective e) (hd : ∀ x, d (e x) ≤ D x)
    (ht : HasTrueCofinality
      (frame (rowArray k) (heightSlab ((Ideal.finiteSet ℕ).pushforward e) r d)) (length τ)) :
    HasTrueCofinality (frame (rowArray k) (slopeIdeal e r D)) (length τ) := by
  have hp := Ideal.finiteSet_isProper.pushforward e
  apply slope_extension (rowArray_regular h.aleph) (heightSlab.proper hp)
    (heightSlab.proper hp) _ ht
  exact heightSlab.mono (ladder_height_le hi d D ⟨0,fun x _ => hd x⟩)

def SlopeAlternative (k : Point δ → Cardinal.{u}) (i t : Point δ)
    (e : ℕ → Point δ) (a : ℕ) (τ : Cardinal.{u}) : Prop :=
  SeparatedSlopes k e a τ (horizontalRow k 0 t) ∨
    (∃ χ, SlopeFrontier k i t e a (fastHeights a) τ χ) ∨
    ∃ χ, SlopeFrontier k i t e a (fastStations e a) (horizontalRow k 0 t) χ

theorem FirstGapLadder.slopes (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hf : SlopeBlock k t a c) :
    SlopeAlternative k i t e a (c 0) := by
  rcases SlopeSite.fast.alternative p h (p.fast_basis h) with ⟨d,hd⟩|h1
  · rcases (SlopeSite.slow p.increasing.injective).alternative p h
        (p.slow_basis h hf) with ⟨b,hb⟩|h2
    · obtain ⟨F,hF,hx,hf',hg'⟩ := slope_majorant (d ∘ e) (b ∘ e)
      exact Or.inl ⟨F,hF,hx,slopeIdeal.cutoff h p.increasing.injective hf' hd,
        slopeIdeal.cutoff h p.increasing.injective hg' hb⟩
    exact Or.inr (Or.inr h2)
  exact Or.inr (Or.inl h1)

end InfinitaryCombinatorics.PCF

/-!
# No frontier fits inside the first two square windows
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

theorem SlopeFrontier.large_gap (z : SlopeFrontier k i t e a r τ χ)
    (hτ : τ ≤ omegaSquareStep (k t)) (p : FirstGapLadder k μ S i t a e c)
    (hg : StrictMono k) :
    omegaSquareStep (k i) < χ ∧ χ ≤ k t ∧
      ∀ j, omegaStep (k i) ≤ k j → χ ≤ k j := by
  have h : χ ≤ k t := z.gap.2.resolve_right (not_lt.mpr (z.bound.trans hτ))
  exact ⟨z.gap.1,h,fun j hj => h.trans (hg.monotone (p.first.2 hj))⟩

/-- A quantitative consequence, not an assumed bound in the main alternative. -/
theorem SlopeAlternative.of_small_gaps (z : SlopeAlternative k i t e a (c 0))
    (p : FirstGapLadder k μ S i t a e c) (hg : StrictMono k)
    (ht : k t ≤ omegaSquareStep (k i)) (hc : c 0 ≤ omegaSquareStep (k t)) :
    SeparatedSlopes k e a (c 0) (horizontalRow k 0 t) := by
  rcases z with h|⟨χ,h⟩|⟨χ,h⟩
  · exact h
  · exact ((h.large_gap hc p hg).1.not_ge ((h.large_gap hc p hg).2.1.trans ht)).elim
  have h' := h.large_gap (p.large.trans hc) p hg
  exact (h'.1.not_ge (h'.2.1.trans ht)).elim

theorem FirstGapLadder.endpoint_slopes (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (he : c 0 = horizontalRow k 0 t) (hb : horizontalRow k 0 t < μ)
    (ht : k t ≤ omegaSquareStep (k i)) :
    SeparatedSlopes k e a (c 0) (c 0) := by
  have hc : c 0 ≤ omegaSquareStep (k t) := by
    rw [he]
    exact (Order.succ_le_of_lt (lt_omegaStep (omegaStep (k t)))).trans
      (le_ciSup (f := fun m : ℕ => omegaStep^[m] (k t)) Cardinal.bddAbove_of_small 2)
  have z := p.slopes h (p.block_of_endpoint h hb (Or.inl he))
  exact he.symm ▸ z.of_small_gaps p h.strict ht hc

end InfinitaryCombinatorics.PCF

/-!
# Sh:805, Theorem 2.7: stationary transfer to two full wedge products
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

/-- The same ladder, with all station coordinates retained, works in both
orientations. The frontier or scale-cut alternatives have not been excluded. -/
theorem FiniteRowClub.stationary_slope_transfer (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c, horizontalRow k 0 t < μ ∧ FirstGapLadder k μ S i t a e c ∧
          GapMeshTransfer k i t a e (c 0) ∧ (∀ m, (k (e m)).IsSingular) ∧
          (GapAnchor k t a c ∨ GapCutOmission k i t a e c) ∧
          (SlopeBlock k t a c → SlopeAlternative k i t e a (c 0)) ∧
          (c 0 = horizontalRow k 0 t ∨ GapAnchor k t a c → SlopeAlternative k i t e a (c 0)) ∧
          (c 0 = horizontalRow k 0 t → k t ≤ omegaSquareStep (k i) →
            SeparatedSlopes k e a (c 0) (c 0))} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨a,ha⟩ := hf.stationary_scale_rigidity hm hd hu hk hb hg hc he hw hbad hS
  refine ⟨a,PcfProject.stationary_mono ?_ ha⟩
  rintro i ⟨hi,hi',hik,hcf,t,e,c,hl,p,hmsh,hs,hr⟩
  exact ⟨hi,hi',hik,hcf,t,e,c,hl,p,hmsh,hs,hr,p.slopes h,
    fun h0 => p.slopes h (p.block_of_endpoint h hl h0),fun h0 => p.endpoint_slopes h h0 hl⟩

end InfinitaryCombinatorics.PCF
