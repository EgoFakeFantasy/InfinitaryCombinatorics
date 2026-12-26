import MorassTwoCofinalMarks

/-! # Constructing two compatible marked lower diagrams in L

The two ordinary simplified morasses have heights κ and κ⁺. They
coincide on every cell below κ. Both have cofinally many critical
descendants of every proper point and arbitrarily late rigid pauses
before each limit, including their respective last levels.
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

set_predicate Pattern_d / morassTwoPattern_m (D θ) in M :=
  ⟪OftenMarked_d(D,θ) ∧ ResetsThrough_d(D,θ)⟫

theoremₛ Pattern_d.copy (pat : Pattern_d D θ) (copy : Copies_d θ D E)
    (Z : M.Models ZF) (lim : M.IsLimitOrdinal θ) : Pattern_d E θ :=
  ⟨copy.often Z lim pat.1,copy.pauses lim.1 pat.2⟩

theoremₛ Protected.pattern (p : Protected θ G B κ P e) (old : ResetsThrough_d P κ)
    (base : Base Z ω θ) (sys : ComparisonSystem_d θ μ B G) :
    ∃ D S, Built_d θ G B D S θ ∧ Copies_d κ P D ∧ Pattern_d D θ := by
  obtain ⟨T,jobs⟩ := requests base
  obtain ⟨D,S,b,c,r⟩ := p.build base sys jobs
  have a : Fulfilled θ T κ D := ⟨p.cut,r⟩
  exact ⟨D,S,b,c,a.marks Z base.lim jobs b.2.2.1,
    a.pauses Z base.ord (c.pauses (base.ord.mem p.cut) old)⟩

theoremₛ patterned_seed (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (all : ∀ x : M.Domain, L_d x) :
    ∃ P V, Seed_d κ P ∧ Pattern_d P κ ∧
      Simplified_d (pairs Z) κ θ V ∧ Pattern_d V κ ∧ Copies_d κ P V := by
  obtain ⟨_,_,_,_,G,net⟩ := network base ht all
  obtain ⟨B,sys⟩ := net.system
  obtain ⟨e,zero,ew⟩ := base.hw.1.1
  have p : Protected κ G B e e e := ⟨base.ord.transitive _ base.wk _ ew,
    fun _ _ i => (zero _ i).elim⟩
  have r : ResetsThrough_d e e := by
    rintro j (rfl|m) lim
    · obtain ⟨x,h⟩ := lim.2.1
      exact (zero _ h).elim
    exact (zero _ m).elim
  obtain ⟨P,_,b,_,a⟩ := p.pattern r base sys
  obtain ⟨V,v,c⟩ := finish b base ht sys
  exact ⟨P,V,seed_of_built b,a,v,a.copy c Z base.lim,c⟩

theoremₛ Seed_d.extend_with_marks (seed : Seed_d κ P) (old : ResetsThrough_d P κ)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) (all : ∀ x : M.Domain, L_d x) :
    ∃ D, Lower_d (pairs Z) κ θ μ D ∧ Pattern_d D θ ∧ Copies_d κ P D := by
  obtain ⟨kt,next⟩ := base.next ht
  obtain ⟨_,_,_,G,net⟩ := delayed_network base ht hu all
  obtain ⟨e,zero,ew⟩ := base.hw.1.1
  obtain ⟨B,sys,free⟩ := no_demands net kt zero
  have p : Protected θ G B κ P e := ⟨kt,fun _ _ h d =>
    seed.initial base (ht.1.transitive _ kt) zero ((base.ord.mem base.wk).mem ew) free G h d⟩
  obtain ⟨_,_,b,copy,pat⟩ := p.pattern old next sys
  obtain ⟨D,s,a⟩ := finish b next hu sys
  have c : Copies_d κ P D := fun i ik w A =>
    (a _ (ht.1.transitive _ kt _ ik) w A).trans (copy _ ik _ _)
  have low : Low_d κ D := fun i ik _ _ z => seed.2.1 i ik _ _ ((c _ ik _ _).mp z)
  refine ⟨D,⟨s,low,?_⟩,pat.copy a Z next.lim,c⟩
  obtain ⟨⟨h,hs,d⟩,_,_⟩ := s
  have o := KP.successor_isOrdinal (ZF.modelsKP Z) ht.1 hs
  have kh := o.transitive _ hs.predecessor_mem _ kt
  exact fun _ m => d.light base o (o.transitive _ kh) low m

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate PreparedLower_d / morassTwoPreparedLower_m (κ θ μ) in M using I :=
  ⟪(∀ P, Seed_d(κ,P) → ResetsThrough_d(P,κ) → ∃ D, Lower_d(κ,θ,μ,D) ∧
      Pattern_d(D,θ) ∧ Copies_d(κ,P,D)) ∧
    ∃ V D, Simplified_d(κ,θ,V) ∧ Pattern_d(V,κ) ∧
      Lower_d(κ,θ,μ,D) ∧ Pattern_d(D,θ) ∧ Copies_d(κ,V,D)⟫

set_predicate Prepare_d / morassTwoPrepare_m () in M using I :=
  ⟪∀ ω κ θ μ, Formula.satisfies_isOmega_iff(ω) →
    (Formula.satisfies_isCardinal_iff(κ) ∧ ω ∈ κ) → Formula.satisfies_isRegularCardinal_iff(κ) →
    hartogs_sat_l(θ,κ) → hartogs_sat_l(μ,θ) → PreparedLower_d(κ,θ,μ)⟫

end

theoremₛ prepare_lower (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) (all : ∀ x : M.Domain, L_d x) :
    PreparedLower_d (pairs Z) κ θ μ := by
  refine ⟨fun _ seed r => seed.extend_with_marks r base ht hu all,?_⟩
  obtain ⟨P,V,seed,p,v,q,c⟩ := patterned_seed base ht all
  obtain ⟨D,d,s,a⟩ := seed.extend_with_marks p.2 base ht hu all
  exact ⟨V,D,v,q,d,s,fun _ m _ _ => (a _ m _ _).trans (c _ m _ _).symm⟩

def prepare : Sentence := ⟨morassTwoPrepare_m,morassTwoPrepare_m_freeClosed⟩

theoremₛ prepare_iff (Z : M.Models ZF) :
    M.SatisfiesSentence prepare ↔ ∀ ω κ θ μ, M.IsOmega ω →
      M.IsUncountableCardinal (pairs Z) ω κ → M.IsRegularCardinal (pairs Z) κ →
      M.IsHartogsNumber (pairs Z) θ κ → M.IsHartogsNumber (pairs Z) μ θ →
      PreparedLower_d (pairs Z) κ θ μ := by
  rw [Structure.satisfiesSentence_iff]
  have step f := morassTwoPrepare_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

theoremₛ prepare_models (H : M.Models ZFL) : M.SatisfiesSentence prepare := by
  let Z := lZF H
  have vl := H.2 _ .constructible
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  have all := (vl_sat_l (ZF.modelsKP Z) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl f)
  apply (prepare_iff Z).mpr
  intro ω κ θ μ hw unc reg ht hu
  exact prepare_lower ⟨js_zfc_l Z vl,hw,unc.2,reg⟩ ht hu all

theoremₛ prepare_derives : Derives ZFL prepare :=
  of_models (.zf .extensionality) fun _ => prepare_models

theoremₛ prepare_in_L_derives : Derives ZF (inL prepare) :=
  in_L _ fun _ => prepare_models

end InfinitaryCombinatorics.Jensen.MorassTwo
