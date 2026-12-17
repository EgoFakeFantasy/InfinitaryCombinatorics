import CategoryHitReduction
import NarrowSlots

/-! Finite partial predictions for a prescribed infinite set of trials. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}
open WidthCoding

/-- A finite set of positions in A past n which cannot all have been
used in n previous trials. This uses finiteness in the model. -/
theoremₛ reservoir (hw : M.IsOmega w) (inf : InfiniteReal_d M w A)
    (hn : M.mem n w) :
    ∃ l, M.mem l w ∧ ∀ s, M.IsSetFunctionFromTo pairs s n w →
      ∃ t, M.mem t l ∧ M.mem t A ∧ M.mem n t ∧ ∀ i, ¬ Entry_d M i t s := by
  obtainₛ U,mem := ⟪t ∈ A | n ∈ t⟫
  have sub : M.MemberSubset U w := fun t ht => inf.1 t ((mem t).mp ht).1
  have ord := hw.isOrdinal kp
  have large : ¬ M.CardinalLessOrEqual pairs U n := by
    intro cap
    obtain_dep ⟨b,hb,bd⟩ := ZF.finite_nat_bound_l pairs zf hw ⟨n,hn,cap⟩ sub
    obtain_dep ⟨j,hj,bj,nj⟩ := above_two Z hw hb hn
    obtain_dep ⟨t,ht,jt⟩ := inf.2 j hj
    have tr := (ord.mem (inf.1 t ht)).transitive
    have tb := bd t ((mem t).mpr ⟨ht,tr j jt n nj⟩)
    exact KP.mem_irrefl_d kp t (tr b (tr j jt b bj) t tb)
  apply Classical.byContradiction
  intro no
  apply large
  apply small_of_finite_subsets Z hw hn
  intro D du fin
  obtain_dep ⟨l,hl,bd⟩ := ZF.finite_nat_bound_l pairs zf hw fin (fun t ht => sub t (du t ht))
  have ex : ∃ s, M.IsSetFunctionFromTo pairs s n w ∧
      ∀ t, M.mem t D → ∃ i, Entry_d M i t s := by
    apply Classical.byContradiction
    intro miss
    apply no
    refine ⟨l,hl,fun s fs => ?_⟩
    apply Classical.byContradiction
    intro bad
    apply miss
    refine ⟨s,fs,fun t ht => ?_⟩
    have both := (mem t).mp (du t ht)
    exact Classical.byContradiction fun none =>
      bad ⟨t,bd t ht,both.1,both.2,fun i it => none ⟨i,it⟩⟩
  obtain_dep ⟨s,fs,covers⟩ := ex
  obtainₛ X,ran := ⟪ranₛ(s)⟫
  have refl : M.CardinalLessOrEqual pairs n n := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨f,hf⟩ := small_range Z (ord.mem hn) refl fs.1 fs.2.1 ran
  obtain_dep ⟨g,hg⟩ := ZF.exists_inclusionInjection zf pairs (source := D) (target := X)
    (fun t ht => (ran t).mpr (covers t ht))
  exact ZF.exists_compositionInjection zf pairs hg hf

section
variable (M : Structure.{u})
set_predicate Mark_d / mark_m (A d t y) in M :=
  ⟪(t ∈ A ∧ ∃ b, entry_sat_l(t,b,d) ∧ Formula.satisfies_isSuccessor_iff(y,b)) ∨
    (t ∉ A ∧ Formula.satisfies_isEmpty_iff(y))⟫

set_predicate Proposal_d / proposal_m (E z t b) in M :=
  ⟪∃ u y, entry_sat_l(u,z,E) ∧ entry_sat_l(t,y,u) ∧
    Formula.satisfies_isSuccessor_iff(y,b)⟫

set_predicate Unused_d / unused_m (s t) in M :=
  ⟪∀ i, ¬ entry_sat_l(i,t,s)⟫
end

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Offer_d / offer_m (w E A d n z) in M using I :=
  ⟪(∀ s, Formula.satisfies_isFunctionFromTo_iff(s,n,w) →
    ∃ t ∈ w, n ∈ t ∧ unused_sat_l(s,t) ∧ ∃ b ∈ w, proposal_sat_l(E,z,t,b)) ∧
    ∀ t b, proposal_sat_l(E,z,t,b) → t ∈ A ∧ entry_sat_l(t,b,d)⟫

theoremₛ offer (hw : M.IsOmega w) (code : Codes pairs w E)
    (inf : InfiniteReal_d M w A) (fd : M.IsSetFunctionFromTo pairs d w w)
    (hn : M.mem n w) : ∃ z, M.mem z w ∧ Offer_d pairs w E A d n z := by
  obtain_dep ⟨l,hl,fresh⟩ := reservoir Z hw inf hn
  have ord := hw.isOrdinal kp
  let ρ := ((Definable.nilEnv w).push A).push d
  let φ : BinarySchema 2 := {
    code := closedₛ mark_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel t y : φ.denote ρ t y ↔ Mark_d M A d t y :=
    readₛ mark_sat_l M Z.1 ((ρ.push t).push y)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨u,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := l) (Y := w) (by
    intro t ht
    by_cases ha : M.mem t A
    · obtain_dep ⟨b,hb,tb⟩ := fd.2.2 t (inf.1 t ha)
      obtain_dep ⟨y,sy,hy⟩ := hw.1.2 b hb
      exact ⟨y,hy,(rel t y).mpr (.inl ⟨ha,b,tb,sy⟩)⟩
    obtain_dep ⟨o,empty,ho⟩ := hw.1.1
    exact ⟨o,ho,(rel t o).mpr (.inr ⟨ha,empty⟩)⟩)
  obtain_dep ⟨D,space,inj⟩ := code
  obtain_dep ⟨z,hz,uz⟩ := inj.1.2.2 u ((space u).mpr ⟨l,hl,fn⟩)
  refine ⟨z,hz,?_,?_⟩
  · intro s fs
    obtain_dep ⟨t,ht,ha,nt,free⟩ := fresh s fs
    obtain_dep ⟨y,ty⟩ := (fn.2.1 t).mp ht
    rcases (rel t y).mp (law t y ty) with ⟨_,b,tb,sy⟩ | bad
    · exact ⟨t,inf.1 t ha,nt,free,b,fd.output_mem_of_pairMember tb,u,y,uz,ty,sy⟩
    exact (bad.1 ha).elim
  rintro t b ⟨v,y,vz,ty,sy⟩
  have eq := inj.2 u v z uz vz
  subst v
  rcases (rel t y).mp (law t y ty) with ⟨ha,x,tx,sx⟩ | bad
  · have eq := Structure.SuccessorOf.predecessor_eq Z.1 (ord.mem (fd.output_mem_of_pairMember tx)) sx sy
    exact ⟨ha,eq ▸ tx⟩
  exact (bad.2 b sy.predecessor_mem).elim

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
