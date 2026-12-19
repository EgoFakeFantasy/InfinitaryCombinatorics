import InfinitaryCombinatorics.PCF.Sh805.RawHeightSwitch

/-!
# Three alternatives for the unchanged site law

The first has a real last nonstandard miss; the second has none
and instead produces an ordered list of genuine lower values,
eventually at divergent heights; the third gives a true transpose
on the original finite rows. No case assumes a horizontal tcf
modulo a bounded ideal at a cut of the prescribed club.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {k : I → Cardinal.{u}} {μ τ : Cardinal.{u}} {U : Ideal I}
  {a : A → Cardinal.{u}} {r : I → ℕ → A} {E : Set I}
  {B : Cardinal.{u} → Set A}

/-- An actual nonstandard gap with no last miss. Its cofinality
need not be the cofinality of the entire height order. -/
def NonstandardHeightCut (a : A → Cardinal.{u}) (r : I → ℕ → A)
    (U : Ideal I) (τ : Cardinal.{u}) : Prop :=
  ∃ (θ : Cardinal.{u}) (_ : θ.IsRegular) (f : Point θ → I → ℕ)
      (b : Point θ → Cardinal.{u}),
    HeightCutChain U (MissingHeight a r U τ) θ f ∧
    (∃ x, ∀ y ≥ x, HeightDiverges U (f y)) ∧ StrictMono b ∧
    (∀ x, b x < τ ∧ (b x).IsRegular ∧
      HasTrueCofinality (frame a (heightLaw U r (f x))) (length (b x))) ∧
    ((∀ y, θ < a y) → HasTrueCofinality
      (frame b (SetIdeal.ofFilter Filter.atTop)) (length τ))

theorem HeightTrap.nonstandard_cut (h : HeightTrap a r U B τ)
    (hn : ¬ ∃ g, LastMissingHeight a r U τ g)
    (he : ∃ g, HeightDiverges U g ∧ MissingHeight a r U τ g) :
    NonstandardHeightCut a r U τ := by
  obtain ⟨g,hg,hm⟩ := he
  obtain ⟨θ,hθ,f,b,hf,hb,ht⟩ := h.missing_cofinal hn ⟨g,hm⟩
  letI := point_nonempty hθ
  have hco (u) (hu : MissingHeight a r U τ u) :
      ∃ x, ∀ z ≥ x, U.Eventually fun i => u i < f z i := by
    obtain ⟨x,hx⟩ := hf.exceeds _ hu
    refine ⟨x,fun z hz => ?_⟩
    rcases hz.eq_or_lt with rfl|hl
    · exact hx
    exact U.eventually_mono (U.eventually_and hx (hf.strict hl)) fun _ hi =>
      hi.1.trans hi.2
  obtain ⟨x,hx⟩ := hco _ hm
  refine ⟨θ,hθ,f,b,hf,⟨x,fun y hy n => ?_⟩,hb,ht,fun hw => ?_⟩
  · exact U.eventually_mono (U.eventually_and (hg n) (hx y hy)) fun _ hi =>
      hi.1.trans hi.2
  exact (h.transpose (fun y => (mk_ord_toType _).trans_lt (hw y)) hco
    (b := b) (fun x => (ht x).2.2)).2

/-- `b n` is the exact cofinality of the (n+1)st finite row over
the original U. ULift only aligns universes in the tail product. -/
def FiniteRowTranspose (k : I → Cardinal.{u}) (U : Ideal I) (τ : Cardinal.{u}) : Prop :=
  ∃ b : ℕ → Cardinal.{u},
    (∀ n, HasTrueCofinality (frame (fun i => finStep (k i) (n+1)) U) (length (b n))) ∧
    (∃ m : ℕ, ∀ n ≥ m, b n < τ ∧ ∃ j, finStep (k j) (n+1) = b n) ∧
    HasTrueCofinality (frame (fun n : ULift.{u} ℕ => b n.down)
      (SetIdeal.ofFilter Filter.atTop)) (length τ) ∧
    ∀ i, ∃ m : ℕ, ∀ n ≥ m, ∀ j, finStep (k j) (n+1) = b n →
      omegaStep (k j) ≠ omegaStep (k i)

end InfinitaryCombinatorics.PCF

/-!
## The bad-height boundary forced by failure of Sh:805, Theorem 2.7

The witness and the bad terminal value are fixed first. Then every
actual law reading it has one of the three outcomes. The statement
is a necessary condition, not the unconditional club conclusion.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {μ τ : Cardinal.{u}}
  {U : Ideal I} {E : Set I}

def BadHeightBoundary (k : I → Cardinal.{u}) (U : Ideal I) (τ : Cardinal.{u}) : Prop :=
  (∃ g, HeightDiverges U g ∧
    LastMissingHeight (rowArray k) (fun i n => (i,n+1)) U τ g) ∨
  NonstandardHeightCut (rowArray k) (fun i n => (i,n+1)) U τ ∨
  ((∀ g, HeightDiverges U g →
      HasTrueCofinality (frame (fun i => finStep (k i) (g i+1)) U) (length τ)) ∧
    FiniteRowTranspose k U τ)

theorem bad_height_boundary (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hrow : ∀ n : ℕ, ∀ ν < μ, OnSupport (fun i => finStep (k i) (n+1)) E ν →
      ν ∈ range (fun i => finStep (k i) (n+1)))
    (hu : U.IsUltrafilterDual) (he : U.Eventually (· ∈ E)) (hlt : τ < μ)
    (hn : τ ∉ range (fun i => Order.succ (omegaStep (k i))))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ)) :
    BadHeightBoundary k U τ := by
  let r (i : I) (n : ℕ) := (i,n+1)
  obtain ⟨B,hB⟩ := jech_9_5 (rowArray_regular hk) (rowArray_progressive hk hp)
  have h := raw_height_trap hk hp hw hB hu ht
  have hmiss := constants_missing hk hp hrow hu he hlt
  by_cases hl : ∃ g, LastMissingHeight (rowArray k) r U τ g
  · obtain ⟨g,hg⟩ := hl
    exact Or.inl ⟨g,HeightDiverges.of_last_bad hmiss hg hu,hg⟩
  right
  by_cases hd : ∃ g, HeightDiverges U g ∧ MissingHeight (rowArray k) r U τ g
  · exact Or.inl (h.nonstandard_cut hl hd)
  right
  have hr : τ.IsRegular := by
    obtain ⟨ν,hν,hν'⟩ := ultra_tcf_indexed (a := fun i => Order.succ (omegaStep (k i)))
      (fun i => isRegular_succ ((hk i).trans (lt_omegaStep _).le)) hu
    exact unique_tcf _ hν' ht ▸ hν
  choose b _ hb using fun n : ℕ => ultra_tcf_indexed h.regular
    (hu.pushforward (fun i => r i n))
  have hwid (x : I × ℕ) : ℵ₀ < rowArray k x := by
    rcases x with ⟨i,_|n⟩
    · exact (hk i).trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hk i).trans_lt (lt_finStep_succ _ n)
  obtain ⟨hlo,ho⟩ := h.constants hwid hmiss hd (b := b) hb
  have htop (n) := (raw_height_iff hk hp hu (fun _ => n) (b n)).mp (hb n)
  refine ⟨fun g hg => (raw_height_iff hk hp hu g τ).mp
      (Classical.byContradiction fun hc => hd ⟨g,hg,hc⟩),
    b,htop,?_,ho,fun i => h.block_escape hd hb hlo (omegaStep_singular (hk i))
      (hw i) hr (fun e => hn ⟨i,e⟩)⟩
  obtain ⟨m,hm⟩ := hlo
  exact ⟨m,fun n hmn => ⟨hm n hmn,hrow n _ ((hm n hmn).trans hlt)
    ⟨U,hu,fun h' => (hu.small_iff_not_eventually _).mp h' he,htop n⟩⟩⟩

variable {δ : Cardinal.{u}} {c : Point δ → Cardinal.{u}}

/-- All three alternatives use the original ultrafilter. Even the
terminal label can be chosen minimal among the offending labels
on the common subclub. -/
theorem FiniteRowClub.boundary_of_failure (hf : FiniteRowClub c μ)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < c i)
    (hw : ∀ i, pseudopower (omegaStep (c i)) = Order.succ (omegaStep (c i)))
    (hbad : ¬ OmegaOneClub c μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧ ∃ τ < μ,
      OnSupport (horizontalRow c 0) E τ ∧ τ ∉ range (horizontalRow c 0) ∧
      (∀ ν < τ, OnSupport (horizontalRow c 0) E ν → ν ∈ range (horizontalRow c 0)) ∧
      ∀ U : Ideal (Point δ), U.IsUltrafilterDual → U.Eventually (· ∈ E) →
        HasTrueCofinality (frame (horizontalRow c 0) U) (length τ) →
          BadHeightBoundary c U τ := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose C hC hrow using hf
  let D := A ∩ ⋂ n, C n
  have hD : IsClub D := hA.inter hcf (IsClub.iInter hcf hω hC)
  let T := {ν | ν < μ ∧ OnSupport (horizontalRow c 0) D ν ∧ ν ∉ range (horizontalRow c 0)}
  have hx : T.Nonempty := by
    by_contra h
    exact hbad ⟨D,hD,fun ν hν hs => Classical.byContradiction fun hn => h ⟨ν,hν,hs,hn⟩⟩
  obtain ⟨τ,⟨ht,hactual,hn⟩,hmin⟩ := wellFounded_lt.has_min T hx
  refine ⟨D,inter_subset_left,hD,τ,ht,hactual,hn,fun ν hν hs =>
    Classical.byContradiction fun he => hmin ν ⟨hν.trans ht,hs,he⟩ hν,?_⟩
  exact fun _ hU he htcf => bad_height_boundary (E := D) (fun i => (hu.trans (hk i)).le)
    (fun i => (mk_ord_toType _).trans_lt (hk i)) hw
    (fun n ν hl hs => hrow n ν hl (hs.mono (fun _ hi => mem_iInter.mp hi.2 n)))
    hU he ht hn htcf

end InfinitaryCombinatorics.PCF
