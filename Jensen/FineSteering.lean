import FinePeak

/-! # Finite steering parameters

Instead of counting standardly many predecessor steps, minimize a
single ordinal among all eligible pairs (q,a) in the model. If it had a
last element, adjoining that element to q would decrease the ordinal.
The defining bounds for the old parameters are unchanged. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U B W s t r β p q i j a b c X Y x y e : M.Domain}

set_predicate Above_d / above_m (q t r) in M :=
  ⟪∀ v, v ∈ r ↔ v ∈ q ∧ t ∈ v⟫

set_predicate Pins_d / pins_m (U B W s p q a) in M :=
  ⟪∀ t ∈ q, Incl_d(a,t) ∧ ∀ r, Above_d(q,t,r) → ¬ Rise_d(U,B,W,s,p,r,t,s)⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Steer_d / steer_m (ω U B W s β p q a) in M using I :=
  ⟪Finite_d(ω,q) ∧ Incl_d(q,β) ∧ Pins_d(U,B,W,s,p,q,a) ∧ Rise_d(U,B,W,s,p,q,a,s)⟫

set_predicate Admissible_d / admissible_m (ω U B W s β p a) in M using I :=
  ⟪∃ q, Steer_d(ω,U,B,W,s,β,p,q,a)⟫

set_predicate Guide_d / guide_m (ω U B W s β p q a) in M using I :=
  ⟪a ∈ β ∧ (∀ i ∈ a, ∃ j ∈ a, i ∈ j) ∧ Steer_d(ω,U,B,W,s,β,p,q,a) ∧
    ∀ i ∈ a, ¬ Rise_d(U,B,W,s,p,q,i,s)⟫
end

variable {Z : M.Models ZF}

theoremₛ above_ex (Z : M.Models ZF) (q t : M.Domain) : ∃ r, Above_d q t r := by
  obtainₛ r, read := ⟪v ∈ q | t ∈ v⟫
  exact ⟨r,read⟩

theoremₛ Pins_d.lower (h : Pins_d U B W s p q a) (ia : M.MemberSubset i a) :
    Pins_d U B W s p q i :=
  fun t ht => ⟨sub_comp ia (h t ht).1,(h t ht).2⟩

theoremₛ Steer_d.adjoin (H : Critical Z ω U B W s β p b)
    (h : Steer_d (pairs Z) ω U B W s β p q a) (ab : M.mem a β)
    (ia : M.mem i a) (last : ∀ j, M.mem j a → ¬ M.mem i j)
    (n : ¬ Rise_d U B W s p q i s) :
    Admissible_d (pairs Z) ω U B W s β p i := by
  have ib := H.bl.1.transitive _ ab _ ia
  have io := H.bl.1.mem ib
  have ao := H.bl.1.mem ab
  have iq t (tq : M.mem t q) := (h.2.2.1 t tq).1 i ia
  obtainₛ T, add := ⟪q ∪ {i}⟫
  have tb : M.MemberSubset T β := fun t ht =>
    ((add t).mp ht).elim (h.2.1 t) fun e => e.symm ▸ ib
  refine ⟨T,ZF.finite_insert_l (pairs Z) Z H.hw h.1 add,tb,?_,
    h.2.2.2.full H.toBasis (H.iu ib) H.pu (sub_comp tb H.bu) ?_⟩
  · intro t ht
    rcases (add t).mp ht with tq|eq
    · have it := iq t tq
      refine ⟨(H.bl.1.mem (h.2.1 t tq)).transitive _ it,?_⟩
      intro r d
      apply (h.2.2.1 t tq).2 r
      intro v
      rw [d v,add v]
      refine ⟨?_,fun z => ⟨Or.inl z.1,z.2⟩⟩
      rintro ⟨hv,tv⟩
      exact ⟨hv.resolve_right fun e => by
        subst v
        exact KP.mem_irrefl_d (ZF.modelsKP Z) i (io.transitive t tv _ it),tv⟩
    · subst t
      refine ⟨sub_id i,?_⟩
      intro r d
      have e : r = q := Z.1.eq_of_same_members _ _ fun v => by
        rw [d v,add v]
        exact ⟨fun hv => hv.1.resolve_right fun eq =>
          KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ hv.2),fun vq => ⟨Or.inl vq,iq v vq⟩⟩
      subst r
      exact n
  · rintro z (za|zq)
    · rcases ao.compare_eq_l Z.1 za ia with eq|zi|iz
      · exact Or.inr ((add z).mpr (Or.inr eq))
      · exact Or.inl zi
      · exact (last z za iz).elim
    exact Or.inr ((add z).mpr (Or.inl zq))

theoremₛ Critical.guide (H : Critical Z ω U B W s β p b) (ib : M.mem i β)
    (wide : Rise_d U B W s p p i s) :
    ∃ a q, Guide_d (pairs Z) ω U B W s β p q a := by
  let I := pairs Z
  obtainₛ E, empty := ⟪∅[M]⟫
  have es : M.MemberSubset E β := fun x h => (empty x h).elim
  have w : Rise_d U B W s p E i s := by
    obtain ⟨X,g,r⟩ := wide
    exact ⟨X,⟨g.1,⟨g.2.1.1,g.2.1.2.1,fun x h => (empty x h).elim,g.2.1.2.2.2⟩,
      fun Y d => g.2.2 Y ⟨d.1,d.2.1,d.2.1,d.2.2.2⟩⟩,r⟩
  have ok : Admissible_d I ω U B W s β p i :=
    ⟨E,ZF.finite_empty_l I Z H.hw empty,es,fun t ht => (empty t ht).elim,w⟩
  obtainₛ D, read := ⟪j ∈ β | Admissible_d(ω,U,B,W,s,β,p,j)⟫ using I
  obtain ⟨a,ad,min⟩ := H.bl.1.least_eq_l Z.1 (fun x h => ((read x).mp h).1)
    ⟨i,(read i).mpr ⟨ib,ok⟩⟩
  obtain ⟨ab,q,h⟩ := (read a).mp ad
  have no j (ja : M.mem j a) : ¬ Admissible_d I ω U B W s β p j := by
    intro h
    have jb := H.bl.1.transitive a ab j ja
    have le := or_sub (H.bl.1.mem jb) (min j ((read j).mpr ⟨jb,h⟩))
    exact KP.mem_irrefl_d (ZF.modelsKP Z) j (le j ja)
  have small j (ja : M.mem j a) (g : Rise_d U B W s p q j s) :=
    no j ja ⟨q,h.1,h.2.1,h.2.2.1.lower ((H.bl.1.mem ab).transitive _ ja),g⟩
  refine ⟨a,q,ab,?_,h,small⟩
  intro j ja
  apply Classical.byContradiction
  exact fun n => no j ja (h.adjoin H ab ja (fun k ka jk => n ⟨k,ka,jk⟩) (small j ja))

theoremₛ Guide_d.approach (H : Critical Z ω U B W s β p b)
    (g : Guide_d (pairs Z) ω U B W s β p q a) (ne : ∃ i, M.mem i a) :
    Approach Z ω U B W s β p q b a :=
  ⟨H,g.1,⟨H.bl.1.mem g.1,ne,g.2.1⟩,sub_comp g.2.2.1.2.1 H.bu,g.2.2.2⟩

end InfinitaryCombinatorics.Jensen.Fine
