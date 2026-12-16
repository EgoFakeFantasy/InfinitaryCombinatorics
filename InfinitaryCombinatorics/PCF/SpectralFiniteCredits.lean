import InfinitaryCombinatorics.PCF.SpectralTestCredits

/-!
# Finite-credit criterion for full spectral nesting

Choose a separate list of credits for each test. Their cardinalities are
not restricted. The only requirement is that each label receive credit
on finitely many tests. First refine the tests, then restrict each row
on the finite list in which it is both credited and supported.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {μ ν θ : Cardinal.{u}} {G : X → Set I} {Λ : Set Cardinal.{u}}

/-- The residual sizes after the local discounts control a single
generating system nested on all cofinalities. -/
theorem LightBook.system_of_credits (book : LightBook a Λ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : ∀ θ, θ.IsRegular → ∃ ρ < θ, ∀ ν, Possible a ν → ν < θ → ν ≤ ρ)
    (P : Cardinal.{u} → Set Cardinal.{u}) (finite : FiniteCredits P)
    (cost : ∀ ν, Possible a ν → AffordableTest a (Λ ∪ P ν) ν) :
    HasSpectralSystem a := by
  classical
  rcases isEmpty_or_nonempty I with h | h
  · exact spectral_full hr hp ((Set.finite_range a).inter_of_left _)
  obtain ⟨k,_,hk,_⟩ := progressive_enumeration hr hp
  choose t ht using fun x : {ν // Possible a ν} => (hk _).mp x.property
  let X := range t
  let b (x : X) := k x.val
  have inj : Function.Injective b := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ e
    have eq : x = y := Subtype.ext ((ht x).symm.trans (e.trans (ht y)))
    exact Subtype.ext (congrArg t eq)
  have all (ν) (h : Possible a ν) : ν ∈ range b :=
    ⟨⟨t ⟨ν,h⟩,mem_range_self _⟩,ht _⟩
  have hb (x : X) : Possible a (b x) := (hk _).mpr (mem_range_self x.val)
  have sp : SeparatedRanks b := by
    intro θ hθ
    obtain ⟨ρ,hρ,cap⟩ := sep θ hθ
    exact ⟨ρ,hρ,fun x => cap _ (hb x)⟩
  obtain ⟨G,hg,low⟩ := book.rows hr hp inj hb
  choose T χ ht size cut using fun x => cost _ (hb x)
  choose V refineV whole using fun x => (ht x).unsplit_subset hr hp
  let J (x : X) := {y | b x ∈ P (b y) ∧ OnSupport a (V y) (b x)}
  have small (x : X) : (J x).Finite :=
    ((finite (b x)).preimage inj.injOn).subset fun _ h => h.1
  choose B sub gen paid using fun x =>
    (hg x).finite_clip hr hp V (small x) (fun y _ => whole y) (fun _ h => h.2)
  have cap (i : I) : #{x // b x ∈ Λ ∧ i ∈ B x} < a i :=
    (mk_le_mk_of_subset (show {x | b x ∈ Λ ∧ i ∈ B x} ⊆ {x | b x ∈ Λ ∧ i ∈ G x} from
      fun x h => ⟨h.1,sub x h.2⟩)).trans_lt (low i)
  apply sp.system_of_excess hr hp inj all gen (fun x => (refineV x).2)
  intro y
  have wd : #(freshSpectrum a (Λ ∪ P (b y)) (V y)) ≤ lift.{u+1} (χ y) :=
    (mk_le_mk_of_subset (show freshSpectrum a (Λ ∪ P (b y)) (V y) ⊆
      freshSpectrum a (Λ ∪ P (b y)) (T y) from fun _ h => ⟨h.1.mono (refineV y).1,h.2⟩)).trans (size y)
  exact (belowIdeal a _).subset_small (cut y)
    (spectralExcess.discount hr inj cap (fun x h p => paid x y ⟨h,p⟩) wd)

end InfinitaryCombinatorics.PCF
