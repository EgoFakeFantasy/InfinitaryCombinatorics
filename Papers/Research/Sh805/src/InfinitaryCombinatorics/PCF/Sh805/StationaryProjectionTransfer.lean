import InfinitaryCombinatorics.PCF.Sh805.StationaryProjectionLaws
import InfinitaryCombinatorics.PCF.Sh805.StrictLadders

/-!
# From a family of projected scales to the original late-row test

Each scale can live on its own subdomain. It need not be cofinal outside
that subdomain. When a cut law concentrates there, restricting that very
law suffices. The narrow-cover premise of the final implication remains
a mathematical obligation; it is not inferred from the existence of scales.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section Ambient

variable {I : Type u} {δ τ ν : Cardinal.{u}} {a : I → Cardinal.{u}}
  {s : I → Point δ} {F : Point τ → Section a} {e : Point δ} {U : Ideal I}

/-- The club can be chosen after the family. The witnessing member may
vary with the index, never the law. -/
def NarrowClubCaps (F : Point τ → Section a) (U : Ideal I) (ζ : Cardinal.{u}) : Prop :=
  ∃ H : Set (Section a), #H < ζ ∧ ∃ D : Set (Point τ), IsClub D ∧
    ∀ α ∈ D, ∃ g ∈ H, U.Eventually fun i => F α i ≤ g i

/-- A small set of original indices may replace arbitrary section
caps. Its size is measured before taking the image; neither the original
law nor the heights are changed. -/
theorem NarrowClubCaps.of_indices {A D : Set (Point τ)} {ζ : Cardinal.{u}}
    (hA : #A < ζ) (hD : IsClub D)
    (h : ∀ α ∈ D, ∃ β ∈ A, U.Eventually fun j => F α j ≤ F β j) :
    NarrowClubCaps F U ζ := by
  refine ⟨F '' A,mk_image_le.trans_lt hA,D,hD,fun α hα => ?_⟩
  obtain ⟨β,hβ,hc⟩ := h α hα
  exact ⟨F β,mem_image_of_mem _ hβ,hc⟩

/-- The initial part of the support need only be small in U. -/
theorem StationaryProjection.narrow_caps_iff (p : StationaryProjection s F e)
    (he : U.Eventually fun i => e < s i)
    (ht : HasTrueCofinality (frame a U) (length ν)) (ζ : Cardinal.{u}) :
    NarrowClubCaps F U ζ ↔ ν < ζ := by
  rw [← cofBelow_iff a ht ζ]
  constructor
  · rintro ⟨H,hs,D,hD,hc⟩
    refine ⟨H,hs,fun v => ?_⟩
    obtain ⟨α,hα,hd⟩ := p _ Subset.rfl (fun i => v i.val) D hD
    obtain ⟨g,hg,h⟩ := hc α hd
    exact ⟨⟨g,hg⟩,U.eventually_mono (U.eventually_and he h) fun i hi =>
      (hα ⟨i,hi.1⟩).le.trans hi.2⟩
  rintro ⟨H,hs,hc⟩
  refine ⟨H,hs,univ,IsClub.univ,fun α _ => ?_⟩
  obtain ⟨g,hg⟩ := hc (F α)
  exact ⟨g.val,g.property,hg⟩

/-- Read the original true cofinality using only a scale on a large
subtype. The comparison law is the actual restriction, not a new choice. -/
theorem StationaryProjection.support_caps_iff {P : Set I}
    {G : Point τ → Section (fun i : P => a i.val)}
    (p : StationaryProjection (fun i : P => s i.val) G e) (hr : ∀ i, (a i).IsRegular)
    (hu : U.IsProper) (hP : U.Eventually (· ∈ P)) (he : U.Eventually fun i => e < s i)
    (ht : HasTrueCofinality (frame a U) (length ν)) (ζ : Cardinal.{u}) :
    NarrowClubCaps G (U.restrictAlong (Subtype.val : P → I)) ζ ↔ ν < ζ := by
  have hv := (restrict_tcf hr hu (true_length_regular hr hu ht) ht hP).2
  apply p.narrow_caps_iff _ hv
  exact U.subset_small he (by rintro _ ⟨j,rfl,hj⟩; exact hj)

end Ambient

section Transfer

variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {S D : Set (Point δ)} {Y : Type u} {m : Y → ℕ} {P : Y → Set (Point δ)}
  {τ : Y → Cardinal.{u}}
  {F : ∀ y, Point (τ y) → Section (fun j : P y => finStep (k j.val) (m y+1))}

/-- A small preassigned family of row scales may use unrelated lengths,
supports and heights. The index y can depend on the cut, the original
law and how far along the rows we have been asked to go. The hypothesis
is needed only at cuts of countable cofinality. -/
theorem FiniteRowClub.omega_of_projected_caps [Nonempty (Point δ)]
    (hf : FiniteRowClub k μ) (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hS : PcfProject.Stationary S) (hD : IsClub D)
    (hy : #Y < δ) (ht : ∀ y, (τ y).IsRegular) (hl : ∀ y, δ < τ y)
    (hF : ∀ y, RowScale (stationBounded (Subtype.val : P y → Point δ)) (F y))
    (hcap : ∀ i ∈ D, i ∈ StrictLimitPoints S → Order.cof (Iio i) = ℵ₀ →
      ∀ U : Ideal (Point δ), CutLaw S i U →
      ∀ a : ℕ, ∃ y : Y, a ≤ m y ∧ U.Eventually (· ∈ P y) ∧
        NarrowClubCaps (F y) (U.restrictAlong (Subtype.val : P y → Point δ))
          (finStep (omegaStep (k i)) (m y+1))) :
    OmegaOneClub k μ := by
  have hr (y : Y) (j : Point δ) := finStep_regular (hu.trans (hk j)).le (m y)
  obtain ⟨b,hp⟩ := common_projection_tail (t := fun y => (Subtype.val : P y → Point δ))
    (G := F) hd hy (fun y => (hF y).stationary_projection hu.le (ht y) (hl y)
      (fun j => hr y j.val) (fun j => (hk j.val).trans (lt_finStep_succ _ _)))
  by_contra hn
  obtain ⟨a,hs⟩ := hf.stationary_strict_ladders hm hd hu hk hb hg hc he hw hn hS
  let _ := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨b',hb'⟩ := exists_gt b
  obtain ⟨i,⟨hi,hcf,_,_,l,c,L⟩,hiD,hbi⟩ :=
    hs _ (hD.inter (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu) (PcfProject.isClub_Ici b'))
  obtain ⟨U,hU,hlu⟩ := exists_ultrafilterDual_ideal_extending _
    (Ideal.finiteSet_isProper (I := ℕ) |>.pushforward l)
  have hcut : CutLaw S i U := ⟨hU,hlu _ ((Ideal.finiteSet ℕ).eventually_of_forall L.sites),
    fun j hj => hlu _ (L.finalSeg j hj)⟩
  obtain ⟨y,ha,hP,hc'⟩ := hcap i hiD hi hcf U hcut a
  obtain ⟨r,hr'⟩ := Nat.exists_eq_add_of_le ha
  have hv : HasTrueCofinality (frame (fun j => finStep (k j) (m y+1)) U)
      (length (c (r+1))) := by
    rw [hr']
    exact L.stable U hU hlu (r+1)
  have hlt := ((hp y).support_caps_iff (s := id) (hr y) hU.isProper hP
    (hcut.finalSeg b (hb'.trans_le hbi)) hv _).mp hc'
  rw [hr'] at hlt
  exact hlt.not_ge (L.late r).1

/-- Raw original-index version of the sufficient late-row test.
For the given cut law and any late starting height one needs a small
index family which covers a club on that same law restricted to its own
large support. This theorem does not assert that such indices exist. -/
theorem FiniteRowClub.omega_of_sparse_indices [Nonempty (Point δ)]
    (hf : FiniteRowClub k μ) (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hS : PcfProject.Stationary S) (hD : IsClub D)
    (hy : #Y < δ) (ht : ∀ y, (τ y).IsRegular) (hl : ∀ y, δ < τ y)
    (hF : ∀ y, RowScale (stationBounded (Subtype.val : P y → Point δ)) (F y))
    (hidx : ∀ i ∈ D, i ∈ StrictLimitPoints S → Order.cof (Iio i) = ℵ₀ →
      ∀ U : Ideal (Point δ), CutLaw S i U →
      ∀ a : ℕ, ∃ y : Y, a ≤ m y ∧ U.Eventually (· ∈ P y) ∧
        ∃ C : Set (Point (τ y)), IsClub C ∧ ∃ A : Set (Point (τ y)), A ⊆ C ∧
          #A < finStep (omegaStep (k i)) (m y+1) ∧
          ∀ α ∈ C, ∃ β ∈ A, (U.restrictAlong (Subtype.val : P y → Point δ)).Eventually
            fun j => F y α j ≤ F y β j) :
    OmegaOneClub k μ := by
  apply hf.omega_of_projected_caps hm hd hu hk hb hg hc he hw hS hD hy ht hl hF
  intro i hi hacc hω U hU a
  obtain ⟨y,ha,hP,C,hC,A,_,hA,h⟩ := hidx i hi hacc hω U hU a
  exact ⟨y,ha,hP,NarrowClubCaps.of_indices hA hC h⟩

end Transfer

end InfinitaryCombinatorics.PCF
