import Formalizations.UniversalNull.StateName
import YesMetaZFC.Model.Forcing.Boolean.NameHomData

/-! Read the chosen name on every old element by a single graph of
regular open values. An entry is a membership test, not a test that the
state meets the element when that element happens to be a set. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M

section
variable (L : M.Models ZF)
local_alias "J" => kpair_interpretation_l M (And.left L) (KP.exists_pair (ZF.modelsKP L))
set_predicate Cell_d / cell_m (D V b t x W) in M using L,L.1 :=
  ⟪∃ C, (∀ a, a ∈ C ↔ Formula.satisfies_extensionalEq_iff_eq(a,x)) ∧
    bv_hit_sat_l(D,V,D,b,t,C,W)⟫

set_predicate Graph_d / graph_m (D V b t A T) in M using J,L,L.1 :=
  ⟪∃ P, Formula.satisfies_isPowerSet_iff(P,D) ∧
    Formula.satisfies_isFunctionFromTo_iff(T,A,P) ∧
    ∀ x W, entry_sat_l(x,W,T) → ropen_sat_l(D,V,D,W) ∧ Cell_d(D,V,b,t,x,W)⟫

set_predicate Truth_d / truth_m () bound in M using J,L,L.1 :=
  ⟪∀ D V b t A, cond_order_sat_l(D,V,D) → b ∈ D → name_sat_l(D,t) →
    ∃ T, Graph_d(D,V,b,t,A,T)⟫
end

theoremₛ truth_in_model : Truth_d zf := by
  intro D V b t A order hb name
  obtainₛ P,pow := ⟪𝒫(D)⟫
  obtainₛ T,fn,read := ⟪x ∈ A ↦ W ∈ P | cell_sat_l(D,V,b,t,x,W)⟫ using pairs
  case total =>
    intro x _
    obtainₛ C,one := ⟪{x}⟫
    obtain_dep ⟨W,hit⟩ := bv_hit_exists_l zf D V D b t C
    exact ⟨W,C,one,hit⟩
  case unique =>
    rintro x _ W Y ⟨C,c,hit⟩ ⟨E,e,hit'⟩
    have eq := Z.1.eq_of_same_members C E fun a => (c a).trans (e a).symm
    subst E
    exact Z.1.eq_of_same_members W Y fun p => (hit p).trans (hit' p).symm
  case bound =>
    rintro _ W _ ⟨_,_,hit⟩
    exact (pow W).mpr fun p hp => ((hit p).mp hp).1
  refine ⟨T,P,pow,fn,?_⟩
  intro x W xw
  obtain_dep ⟨_,C,one,hit⟩ := (read x W).mp xw
  exact ⟨hit.regular_l zf order hb name,C,one,hit⟩

def truth : Sentence := ⟨truth_m,truth_m_freeClosed⟩

theoremₛ derives_truth : Derives ZFC truth := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  exact fun f => (truth_sat_l (ZFC.models_zf_l z) (⟨Fin.elim0,f⟩ : Env N 0)).mpr (truth_in_model z)

variable {D V b t A T : M.Domain} {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D Ω

theoremₛ read_graph (order : Cond_order_d M D V D)
    (graph : Graph_d zf D V b t A T) (gen : Generic_d M D V D Ω) (hb : Ω b)
    {H : (later).Domain} (value : Qval_d M D V D Ω t H) :
    ∃ j : M.Domain → (later).Domain, Function.Injective j ∧
      (∀ x s, Check_d M b x s → Qval_d M D V D Ω s (j x)) ∧
      ∀ x W, ent x W T → ((∃ p, Ω p ∧ M.mem p W) ↔ (later).mem (j x) H) := by
  obtain_dep ⟨j,checks,full,inj⟩ := check_map_l order zf gen hb
  obtain_dep ⟨_,_,_,read⟩ := graph
  refine ⟨j,inj,checks,?_⟩
  intro x W xw
  obtain_dep ⟨_,C,one,hit⟩ := read x W xw
  apply (hit.value_l zf order gen hb value j full checks).trans
  exact ⟨fun ⟨a,ha,h⟩ => (one a).mp ha ▸ h,fun h => ⟨x,(one x).mpr rfl,h⟩⟩


/-- Fix the name and the ground graph before quantifying over generics.
A is the set of old arguments to query. The carrier argument can be
its check name, and the two constraint families may be new. -/
theoremₛ choose_and_read (order : Cond_order_d M D V D) (hb : M.mem b D)
    (A B S z F G : M.Domain) (nb : Name_d M D B) (ns : Name_d M D S)
    (nz : Name_d M D z) (nf : Name_d M D F) (ng : Name_d M D G) :
    ∃ t T, Name_d M D t ∧ Graph_d zf D V b t A T ∧
    ∀ Ω : M.Domain → Prop, ∀ gen : Generic_d M D V D Ω, Ω b →
      let N := extension_l M zf D V D Ω
      let L := preserves_zfc_l order Z gen
      let K := kpair_interpretation_l N L.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l L)))
      ∀ B' S' z' F' G' : N.Domain, Qval_d M D V D Ω B B' → Qval_d M D V D Ω S S' →
        Qval_d M D V D Ω z z' → Qval_d M D V D Ω F F' → Qval_d M D V D Ω G G' →
        Compatible_d K B' S' z' F' G' →
        ∃ H : N.Domain, Qval_d M D V D Ω t H ∧ State_d K B' S' z' H ∧
          N.MemberSubset F' H ∧ N.MemberSubset G' H ∧
          ∃ j : M.Domain → N.Domain, Function.Injective j ∧
            (∀ x s, Check_d M b x s → Qval_d M D V D Ω s (j x)) ∧
            ∀ x W, ent x W T → ((∃ p, Ω p ∧ M.mem p W) ↔ N.mem (j x) H) := by
  obtain_dep ⟨t,nt,_,all⟩ := names_in_model Z D V B S z F G order nb ns nz nf ng
  obtain_dep ⟨T,graph⟩ := truth_in_model Z D V b t A order hb nt
  refine ⟨t,T,nt,graph,?_⟩
  intro Ω gen gb N L K B' S' z' F' G' vB vS vz vF vG good
  obtain_dep ⟨H,ht⟩ := name_value_l (R := V) (z := D) (U := Ω) nt
  let η : Env N 5 := (((((Definable.nilEnv B').push B').push S').push z').push F').push G'
  let ρ : Env M 6 := ⟨Surface.sp_cons t (Surface.sp_cons G (Surface.sp_cons F
    (Surface.sp_cons z (Surface.sp_cons S (Surface.sp_cons B Fin.elim0))))),fun _ => D⟩
  have val : ∀ i, Qval_d M D V D Ω (ρ.bound i) ((η.push H).bound i) :=
    Fin.cases ht (Fin.cases vG (Fin.cases vF (Fin.cases vz (Fin.cases vS
      (Fin.cases vB (fun i => Fin.elim0 i))))))
  have sat := (forcing_closed_truth_l zf order gen answer.code.erase answer.code.closed ρ
    (η.push H) val).mp ⟨b,gb,all b hb (gen.proper b gb).2⟩
  have ok := (read_answer L η H).mp ((UnarySchema.denote_iff answer η H).mpr sat) good
  exact ⟨H,ht,ok.1,ok.2.1,ok.2.2,read_graph Z order graph gen gb ht⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
