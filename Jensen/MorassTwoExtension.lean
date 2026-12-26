import MorassTwoFixed

/-! # Lower diagrams and a common initial segment in L

These assertions concern the entire lower morass, including its top.
The companion is a gap-one diagram whose rows below κ are literally
the same cells. Its arrows are not taken to be embeddings.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Lower_d / morassTwoLower_m (κ θ μ D) in M using I :=
  ⟪Simplified_d(θ,μ,D) ∧ Low_d(κ,D) ∧ ∀ j ∈ κ, Light_d(κ,D,j)⟫

set_predicate CanExtend_d / morassTwoCanExtend_m (κ θ μ) in M using I :=
  ⟪(∀ P, Seed_d(κ,P) → ∃ D, Lower_d(κ,θ,μ,D) ∧ Copies_d(κ,P,D)) ∧
    ∃ V D, Simplified_d(κ,θ,V) ∧ Lower_d(κ,θ,μ,D) ∧ Copies_d(κ,V,D)⟫

set_predicate Extension_d / morassTwoExtension_m () in M using I :=
  ⟪∀ ω κ θ μ, Formula.satisfies_isOmega_iff(ω) →
    (Formula.satisfies_isCardinal_iff(κ) ∧ ω ∈ κ) → Formula.satisfies_isRegularCardinal_iff(κ) →
    hartogs_sat_l(θ,κ) → hartogs_sat_l(μ,θ) → CanExtend_d(κ,θ,μ)⟫

end

theoremₛ Seed_d.extend (seed : Seed_d κ P)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) (all : ∀ x : M.Domain, L_d x) :
    ∃ D, Lower_d (pairs Z) κ θ μ D ∧ Copies_d κ P D := by
  obtain ⟨kt,next⟩ := base.next ht
  obtain ⟨_,_,_,_,net⟩ := delayed_network base ht hu all
  obtain ⟨e,zero,ew⟩ := base.hw.1.1
  obtain ⟨_,sys,free⟩ := no_demands net kt zero
  obtain ⟨_,_,b,copy⟩ := seed.build base ht sys zero ((base.ord.mem base.wk).mem ew) free
  obtain ⟨D,s,a⟩ := finish b next hu sys
  have c : Copies_d κ P D := fun i ik w A =>
    (a _ (ht.1.transitive _ kt _ ik) w A).trans (copy _ ik _ _)
  have low : Low_d κ D := fun i ik _ _ z => seed.2.1 i ik _ _ ((c _ ik _ _).mp z)
  refine ⟨D,⟨s,low,?_⟩,c⟩
  obtain ⟨⟨h,hs,d⟩,_,_⟩ := s
  have o := KP.successor_isOrdinal (ZF.modelsKP Z) ht.1 hs
  have kh := o.transitive _ hs.predecessor_mem _ kt
  exact fun _ m => d.light base o (o.transitive _ kh) low m

theoremₛ can_extend (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) (all : ∀ x : M.Domain, L_d x) :
    CanExtend_d (pairs Z) κ θ μ := by
  refine ⟨fun _ seed => seed.extend base ht hu all,?_⟩
  obtain ⟨P,V,seed,v,a⟩ := seed_exists base ht all
  obtain ⟨D,d,c⟩ := seed.extend base ht hu all
  exact ⟨V,D,v,d,fun _ m _ _ => (c _ m _ _).trans (a _ m _ _).symm⟩

def extension : Sentence := ⟨morassTwoExtension_m,morassTwoExtension_m_freeClosed⟩

theoremₛ extension_iff (Z : M.Models ZF) :
    M.SatisfiesSentence extension ↔ ∀ ω κ θ μ, M.IsOmega ω →
      M.IsUncountableCardinal (pairs Z) ω κ → M.IsRegularCardinal (pairs Z) κ →
      M.IsHartogsNumber (pairs Z) θ κ → M.IsHartogsNumber (pairs Z) μ θ →
      CanExtend_d (pairs Z) κ θ μ := by
  rw [Structure.satisfiesSentence_iff]
  have step f := morassTwoExtension_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

theoremₛ extension_models (H : M.Models ZFL) : M.SatisfiesSentence extension := by
  let Z := lZF H
  have vl := H.2 _ .constructible
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  have all := (vl_sat_l (ZF.modelsKP Z) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl f)
  apply (extension_iff Z).mpr
  intro ω κ θ μ hw unc reg ht hu
  exact can_extend ⟨js_zfc_l Z vl,hw,unc.2,reg⟩ ht hu all

theoremₛ extension_derives : Derives ZFL extension :=
  of_models (.zf .extensionality) fun _ => extension_models

theoremₛ extension_in_L_derives : Derives ZF (inL extension) :=
  in_L _ fun _ => extension_models

end InfinitaryCombinatorics.Jensen.MorassTwo
