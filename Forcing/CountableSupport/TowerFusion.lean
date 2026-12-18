import TowerHistory

/-! Selection with shrinking domains in arbitrary models of ZFC. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F
local_alias "along" => Along pairs w

variable {q' : Unary M} {r' : Binary M}

/- Each request includes the new unary condition. Indices past the
previous history impose no additional edge requirement. -/
variable (M : Structure.{u}) in
private set_predicate Ticket_d / ticket_m (Q R F i j n x) in M :=
  ⟪node_sat_l(Q,i,n,x) ∧ (j ∈ i → ∃ y, seen_sat_l(F,j,n,y) ∧ edge_sat_l(R,j,i,n,y,x))⟫

variable (M : Structure.{u}) in
private set_predicate Assigned_d / assigned_m (D Q R F i t E j k) in M :=
  ⟪∃ n ∈ t, ∃ x, tag_sat_l(D,E,k,n,x) ∧ ticket_sat_l(Q,R,F,i,j,n,x)⟫

def Extensible (I : kpair_convention_l.Interpretation M) (w s p D : M.Domain)
    (q : Unary M) (r : Binary M) : Prop :=
  ∀ i F t, M.mem i p → Sp_inf_d I w t → Fe_subset_d I w t s → Traces I w D i F t q r →
    ∀ U, M.MemberSubset U i → Finite_d I w U →
      Along I w t (fun n => ∃ x, Cell_d M D n x ∧ q i n x ∧
        ∀ j, M.mem j U → ∃ y, Seen_d M F j n y ∧ r j i n y x)

theoremₛ p_limit (hw : M.IsOmega w) (pn : PAt_d pairs w p) : M.IsLimitOrdinal p := by
  obtainₛ P,power := ⟪𝒫(w)⟫
  exact ZF.infiniteCardinal_isLimitOrdinal zf pairs hw (ZF.omega_cardinal_l pairs zf hw)
    ⟨pn.1,ZF.exists_inclusionInjection zf pairs
      (pn.1.1.transitive.memberSubset (p_large Z hw power pn))⟩

private theoremₛ extend (hw : M.IsOmega w) (pn : PAt_d pairs w p) (hi : M.mem i p)
    (rep : Represents M p D Q R q' r') (spaces : Fibres pairs w D)
    (step : Extensible pairs w s p D q' r') (ht : inf t) (ts : fe t s)
    (tr : Traces pairs w D i F t q' r') :
    ∃ u g, inf u ∧ M.MemberSubset u t ∧ seq g u ∧ (∀ n x, ent n x g → Cell_d M D n x) ∧
      along u (fun n => ∃ x, ent n x g ∧ Node_d M Q i n x) ∧
      ∀ j, M.mem j i → along u (fun n => ∃ x y, Seen_d M F j n x ∧ ent n y g ∧ Edge_d M R j i n x y) := by
  obtain_dep ⟨α,lt,ia⟩ := (p_limit Z hw pn).2.2 i hi
  have sel : Selects pairs w t D α (Ticket_d M Q R F i) := by
    apply small_select Z hw pn lt ⟨i,ia⟩ spaces ht
    · intro E
      let ρ := (((((((Definable.nilEnv w).push D).push Q).push R).push F).push i).push t).push E
      let φ : BinarySchema 7 := {
        code := closedₛ assigned_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
      have rel j k : φ.denote ρ j k ↔ Assigned_d M D Q R F i t E j k :=
        readₛ assigned_sat_l M Z.1 ((ρ.push j).push k)
          (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
      obtain_dep ⟨_,_,H,fn,read⟩ := ZF.fiber_function_l pairs zf φ ρ α w
      refine ⟨H,⟨fn.1,fn.2.1⟩,?_⟩
      intro j A ja k
      exact (((read j A).mp ja).2 k).trans (and_congr_right fun _ => rel j k)
    intro U _ fu
    obtainₛ V,cut := ⟪j ∈ U | j ∈ i⟫
    have fv := ZF.finite_subset_l pairs zf fu (show M.MemberSubset V U from fun j hj => ((cut j).mp hj).1)
    apply Along.mono Z (step i F t hi ht ts tr V (fun j hj => ((cut j).mp hj).2) fv)
    rintro n ⟨x,cx,q,r⟩
    refine ⟨x,cx,fun j hj => ⟨(rep.unary i n x hi cx).mpr q,?_⟩⟩
    intro ji
    obtain_dep ⟨y,seen,e⟩ := r j ((cut j).mpr ⟨hj,ji⟩)
    exact ⟨y,seen,(rep.binary j i n y x (pn.1.1.transitive i hi j ji) hi (tr.cells j n y seen) cx).mpr e⟩
  obtain_dep ⟨u,g,hu,ut,fg,cells,ok⟩ := sel
  refine ⟨u,g,hu,ut,fg,cells,?_,?_⟩
  · apply Along.mono Z (ok i ia)
    rintro n ⟨x,nx,h⟩
    exact ⟨x,nx,h.1⟩
  intro j ji
  apply Along.mono Z (ok j ((pn.1.1.mem lt).transitive i ia j ji))
  rintro n ⟨y,ny,h⟩
  obtain_dep ⟨x,seen,e⟩ := h.2 ji
  exact ⟨x,y,seen,ny,e⟩

/-- Fusion of a definable diagram of length 𝔭. There is no assumption
that 𝔭 is regular. At every stage all previous rows can be handled by
centered selection, while the final choice uses the decreasing domains. -/
theoremₛ fuse (hw : M.IsOmega w) (pn : PAt_d pairs w p) (closed : Closed pairs w p)
    (hs : inf s) (spaces : Fibres pairs w D) (rep : Represents M p D Q R q' r')
    (step : Extensible pairs w s p D q' r') :
    ∃ t F, inf t ∧ fe t s ∧ Traces pairs w D p F t q' r' := by
  let ρ := (((((Definable.nilEnv w).push w).push s).push D).push Q).push R
  let φ : BinarySchema 5 := {
    code := closedₛ extend_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel F g : φ.denote ρ F g ↔ Extend_d pairs w s D Q R F g :=
    readₛ extend_sat_l pairs Z.1 ((ρ.push F).push g)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,sq,rows,links⟩ := build Z hw pn.1.1 (Row_d pairs w s D Q)
    (Next_d pairs w R) φ ρ rel (by
      intro i F hi sq rows links
      obtain_dep ⟨t,ht,ts,low,tr⟩ := history Z hw pn.1.1 closed rep hs (pn.1.1.mem hi)
        (pn.1.1.transitive.memberSubset hi) sq rows links
      obtain_dep ⟨u,g,hu,ut,fg,cells,good,more⟩ := extend Z hw pn hi rep spaces step ht ts tr
      have le := below Z hw ut
      refine ⟨g,⟨u,fg.2,hu,fe_subset_trans_l pairs zf hw le ts,fg.1,cells,good⟩,?_⟩
      intro j f jf
      obtain_dep ⟨a,d,_⟩ := rows j f jf
      refine ⟨a,u,d,fg.2,fe_subset_trans_l pairs zf hw le (low j f a jf d),?_⟩
      have go : along u (fun n => ∃ x y, ent n x f ∧ ent n y g ∧ Edge_d M R j i n x y) := by
        apply Along.mono Z (more j ((sq.2 j).mpr ⟨f,jf⟩))
        rintro n ⟨x,y,⟨f',jf',nx⟩,ny,e⟩
        exact ⟨x,y,(sq.1.2 j f' f jf' jf) ▸ nx,ny,e⟩
      exact go)
  obtain_dep ⟨t,ht,ts,_,tr⟩ := history Z hw pn.1.1 closed rep hs pn.1.1 (fun _ => id) sq rows links
  exact ⟨t,F,ht,ts,tr⟩

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
