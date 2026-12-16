import InfinitaryCombinatorics.PCF.SpectralFixedPoint

/-!
# The two-coordinate ideal of failed spectral selection

The same ultrafilter on pairs simultaneously ignores every family
passing the transfer test and concentrates, modulo the local threshold
ideal, on the genuine cofinality of each row. In particular this is
not an ultrafilter picked after choosing a particular family of rows.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I : Type u} {X : Type v} {a : I → Cardinal.{u}}
    {b : X → Cardinal.{u}} {B C : X → Set I}

theorem SpectralTransfer.empty (a : I → Cardinal.{u}) (b : X → Cardinal.{u}) :
    SpectralTransfer a b (fun _ => ∅) :=
  fun _ _ _ _ hu _ _ he => (hu.isProper.not_eventually_false he).elim

theorem SpectralTransfer.union (h : SpectralTransfer a b B) (k : SpectralTransfer a b C) :
    SpectralTransfer a b (fun x => B x ∪ C x) := by
  intro U p η ν hu h₁ h₂ he
  rcases hu.small_or_compl_small (fun i => i ∈ B (p i)) with hs|hs
  · apply k U p η ν hu h₁ h₂
    exact U.subset_small (U.union_small he hs) fun _ hh =>
      or_iff_not_imp_right.mpr fun h h' => hh (h'.resolve_left h)
  exact h U p η ν hu h₁ h₂ hs

/-- A relation is small if it is covered by a transfer family up
to an error omitting the designated cofinality in each vertical fibre.
Neither projections nor errors are required to be uniform in the label. -/
def spectralPairIdeal (a : I → Cardinal.{u}) (b : X → Cardinal.{u}) : Ideal (I × X) where
  Small R := ∃ C, SpectralTransfer a b C ∧
    ∀ x, ¬ OnSupport a {i | R (i,x) ∧ i ∉ C x} (b x)
  empty_small := ⟨_,SpectralTransfer.empty a b,fun _ ⟨U,_,hn,_⟩ =>
    hn (U.subset_small U.empty_small fun _ h => h.1)⟩
  subset_small := by
    rintro R S ⟨C,hc,hs⟩ h
    exact ⟨C,hc,fun x ho => hs x (ho.mono fun _ hi => ⟨h _ hi.1,hi.2⟩)⟩
  union_small := by
    rintro R S ⟨B,hb,hr⟩ ⟨C,hc,hs⟩
    refine ⟨_,hb.union hc,?_⟩
    rintro x ⟨U,hu,hn,ht⟩
    apply hn
    have h₁ : U.Small (· ∈ {i | R (i,x) ∧ i ∉ B x}) :=
      by_contra fun h => hr x ⟨U,hu,h,ht⟩
    have h₂ : U.Small (· ∈ {i | S (i,x) ∧ i ∉ C x}) :=
      by_contra fun h => hs x ⟨U,hu,h,ht⟩
    exact U.subset_small (U.union_small h₁ h₂) fun _ hi =>
      hi.1.imp (fun h => ⟨h,fun e => hi.2 (Or.inl e)⟩) (fun h => ⟨h,fun e => hi.2 (Or.inr e)⟩)

theorem SpectralTransfer.pairs_small (h : SpectralTransfer a b B) :
    (spectralPairIdeal a b).Small (fun z => z.1 ∈ B z.2) := by
  refine ⟨B,h,?_⟩
  rintro x ⟨U,_,hn,_⟩
  exact hn (U.subset_small U.empty_small fun _ hi => (hi.2 hi.1).elim)

theorem spectralPairIdeal.vertical {R : Set (I × X)}
    (h : ∀ x, ¬ OnSupport a {i | (i,x) ∈ R} (b x)) :
    (spectralPairIdeal a b).Small (· ∈ R) :=
  ⟨_,SpectralTransfer.empty a b,fun x hs => h x (hs.mono fun _ hi => hi.1)⟩

/-- Exact dual characterization. The labels in b need not be distinct. -/
theorem spectralPairIdeal_proper_iff (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ x, Possible a (b x)) (hf : ∀ τ, Possible a τ → τ ∈ range b) :
    (spectralPairIdeal a b).IsProper ↔ ¬ ∃ B, SpectralSystem a b B := by
  apply not_congr
  constructor
  · rintro ⟨B,hb',h⟩
    have hg (x) : Generates a (b x) (B x) := by
      have hs := hb'.bound hr hp (b x) (hb x)
      obtain ⟨T,hT,h0⟩ := hs
      have hx : OnSupport a T (b x) := by
        obtain ⟨_,U,hu,ht⟩ := hb x
        exact ⟨U,hu,ultra_generator hr hp hT hu ht,ht⟩
      apply generator_of_ultra hr hp ((belowIdeal a _).subset_small h0 (B := (· ∈ B x))
        (fun _ hi => ⟨x,hx,hi⟩))
      intro U hu ht hn
      exact h x ⟨U,hu,fun hw => hu.isProper (U.subset_small
        (U.union_small hn hw) fun _ _ => or_iff_not_imp_left.mpr fun hh => ⟨trivial,hh⟩),ht⟩
    exact (spectralSystem_iff_transfer hr hp hb hf).mpr ⟨B,hg,hb'⟩
  rintro ⟨B,h⟩
  exact ⟨B,h.transfer hr hp hb hf,fun x hs =>
    (h.generates x).not_on_compl hr hp (hs.mono fun _ hi => hi.2)⟩

variable {Z : Ideal (I × X)}

/-- The second projection follows every spectral trace seen by the
first, even if no single row contains all the first projection sees. -/
theorem spectralPairIdeal.shadow (hz : Z.IsUltrafilterDual)
    (he : Ideal.Le (spectralPairIdeal a b) Z) {S : Set I}
    (hs : ¬ (Z.pushforward Prod.fst).Small (· ∈ S)) :
    (Z.pushforward Prod.snd).Eventually fun x => OnSupport a S (b x) := by
  let R := {z : I × X | z.1 ∈ S ∧ ¬ OnSupport a S (b z.2)}
  have small : (spectralPairIdeal a b).Small (· ∈ R) := by
    apply spectralPairIdeal.vertical
    rintro x ⟨U,hu,hn,ht⟩
    have hh : OnSupport a S (b x) :=
      ⟨U,hu,fun h => hn (U.subset_small h fun _ hi => hi.1),ht⟩
    exact hn (U.subset_small U.empty_small fun _ hi => (hi.2 hh).elim)
  exact Z.subset_small (Z.union_small (he _ small)
    ((hz.small_or_compl_small (fun z => z.1 ∈ S)).resolve_left hs)) fun z h =>
    or_iff_not_imp_right.mpr fun e => ⟨not_not.mp e,h⟩

end InfinitaryCombinatorics.PCF
