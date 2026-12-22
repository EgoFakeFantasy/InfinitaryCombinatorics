import Formalizations.UniversalNull.AtBirth
import GuardrailColors

/-! Count the actual induced automorphisms, not just the underlying
permutations. The same finite table can never induce two different
maps on the completed product. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
variable {A C E H J K Y U G S z F L W : M.Domain}

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Presents_d / presents_m (w P z C H A R n h f) in M using K₀ :=
  ⟪aut_sat_l(w,z,w,f) ∧ (∀ i ∈ w, i ∉ n → entry_sat_l(i,i,f)) ∧
    ∃ l, aut_sat_l(C,H,C,l) ∧ lift_sat_l(C,A,R,l,h) ∧
    ∀ c d, entry_sat_l(c,d,l) → ∃ p q a, kpair_sat_l(c,p,a) ∧
      kpair_sat_l(d,q,a) ∧ movesKeys_sat_l(w,P,f,p,q)⟫

set_predicate Bounded_d / bounded_m (w P z C H A R n h) in M using K₀ :=
  ⟪∃ f, Presents_d(w,P,z,C,H,A,R,n,h,f)⟫

set_predicate Code_d / code_m (w P z C H A R n h t) in M using K₀ :=
  ⟪∃ f, Presents_d(w,P,z,C,H,A,R,n,h,f) ∧ Formula.satisfies_isRestriction_iff(t,f,n)⟫
end

theoremₛ table_inj (sys : System_d pairs w P X T S b D V)
    (plain : Ordinary_d pairs D V E J C H) (big : Regular_d M C H A R z)
    (first : Code_d pairs w P z C H A R n h t)
    (second : Code_d pairs w P z C H A R n g t) : h = g := by
  obtain_dep ⟨f,⟨pf,bf,l,al,hl,ml⟩,tf⟩ := first
  obtain_dep ⟨r,⟨pr,br,m,am,gm,mm⟩,tr⟩ := second
  have same c d e (cd : ent c d l) (ce : ent c e m) : d = e := by
    obtain_dep ⟨p,q,a,cp,dq,mq⟩ := ml c d cd
    obtain_dep ⟨p',q',a',cp',eq',mq'⟩ := mm c e ce
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cp cp'
    have lab y u (hy : M.mem y C) (key : KPair_d M y u a) :
        M.IsSetFunctionFromTo pairs u X T := by
      obtain_dep ⟨s,hs,_,_,p⟩ := (plain.1 y).mp hy
      exact ((sys.2.1 u).mp ((kpair_injective_l M p key).1 ▸ hs)).1
    have eq := label_ext Z sys.1 (lab d q (al.domain c d cd).2 dq)
      (lab e q' (am.domain c e ce).2 eq') (by
      intro i hi x hx v
      by_cases hn : M.mem i n
      · obtain_dep ⟨j,ij⟩ := pf.total i hi
        have ij' := ((tr.2 i j).mp ((tf.2 i j).mpr ⟨hn,ij⟩)).2
        exact (mq i hi j ij x hx v).trans (mq' i hi j ij' x hx v).symm
      exact (mq i hi i (bf i hi hn) x hx v).trans
        (mq' i hi i (br i hi hn) x hx v).symm)
    exact (pairs).unique dq (eq.symm ▸ eq')
  have equal x y : ent x y h ↔ ent x y g := by
    constructor
    · intro xy
      apply write_motion Z am gm big (hl.1.1.1.input_mem_of_pairMember xy)
        (hl.1.1.1.output_mem_of_pairMember xy)
      intro c e ce
      obtain_dep ⟨d,cd⟩ := al.total c (am.domain c e ce).1
      exact (same c d e cd ce) ▸ read_motion Z al hl xy cd
    intro xy
    apply write_motion Z al hl big (gm.1.1.1.input_mem_of_pairMember xy)
      (gm.1.1.1.output_mem_of_pairMember xy)
    intro c d cd
    obtain_dep ⟨e,ce⟩ := am.total c (al.domain c d cd).1
    exact (same c d e cd ce).symm ▸ read_motion Z am gm xy ce
  apply Z.1.eq_of_same_members
  intro v
  constructor
  · intro vh
    obtain_dep ⟨x,y,key⟩ := hl.1.1.1.1.1 v vh
    obtain_dep ⟨u,pair,ug⟩ := (equal x y).mp ⟨v,key,vh⟩
    exact ((pairs).unique pair key) ▸ ug
  intro vg
  obtain_dep ⟨x,y,key⟩ := gm.1.1.1.1.1 v vg
  obtain_dep ⟨u,pair,uh⟩ := (equal x y).mpr ⟨v,key,vg⟩
  exact ((pairs).unique pair key) ▸ uh

theoremₛ count_group (hw : M.IsOmega w) (sys : System_d pairs w P X T S b D V)
    (plain : Ordinary_d pairs D V E J C H) (big : Regular_d M C H A R z)
    (group : KeyGroup_d pairs w P z C H A R G) : M.CardinalLessOrEqual pairs G w := by
  let η := (((((((Definable.nilEnv w).push w).push P).push z).push C).push H).push A).push R
  let φ : BinarySchema 7 := {
    code := closedₛ bounded_m (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read n h : φ.denote η n h ↔ Bounded_d pairs w P z C H A R n h :=
    readₛ bounded_sat_l pairs Z.1 ((η.push n).push h) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  refine ZFC.countable_cover_l pairs Z hw φ η (CantorMass.refl Z w) ?_ ?_
  · intro n hn B cut
    obtainₛ Q,space := ⟪n ⟶ w⟫ using pairs
    have count := Guardrail.root_palette Z hw ⟨ZF.omega_cardinal_l pairs zf hw,CantorMass.refl Z w⟩
      ⟨n,hn,CantorMass.refl Z n⟩ (CantorMass.refl Z w) space
    let ψ : BinarySchema 8 := {
      code := closedₛ code_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
        (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have spec h t : ψ.denote (η.push n) h t ↔ Code_d pairs w P z C H A R n h t :=
      readₛ code_sat_l pairs Z.1 (((η.push n).push h).push t) (.bound 9) (.bound 8)
        (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    obtain_dep ⟨r,fn,law⟩ := ZFC.uniformize_formula_l pairs Z ψ (η.push n) (X := B) (Y := Q) (by
      intro h hb
      obtain_dep ⟨f,pres⟩ := (read n h).mp ((cut h).mp hb).2
      have aut := pres.1
      have ff : M.IsSetFunctionFromTo pairs f w w := by
        refine ⟨⟨aut.graph,aut.functional⟩,?_,?_⟩
        · exact fun i => ⟨aut.total i,fun ⟨j,ij⟩ => (aut.domain i j ij).1⟩
        intro i hi
        obtain_dep ⟨j,ij⟩ := aut.total i hi
        exact ⟨j,(aut.domain i j ij).2,ij⟩
      obtainₛ t,res := ⟪f ↾ n⟫ using pairs
      exact ⟨t,(space t).mpr (res.isSetFunctionFromTo ff ((hw.isOrdinal kp).transitive.memberSubset hn)),
        (spec h t).mpr ⟨f,pres,res⟩⟩)
    exact CantorMass.trans Z ⟨r,fn,fun h g t ht gt => table_inj Z sys plain big
      ((spec h t).mp (law h t ht)) ((spec g t).mp (law g t gt))⟩ count
  intro h hg
  obtain_dep ⟨l,⟨al,f,pf,⟨n,hn,bound⟩,move⟩,lift⟩ := (group h).mp hg
  exact ⟨n,hn,(read n h).mpr ⟨f,pf,bound,l,al,lift,move⟩⟩

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate KeyCount_d / keyCount_m () bound in M using K₀ :=
  ⟪∀ w P X T S b D V E J C H A R z G, Formula.satisfies_isOmega_iff(w) →
    system_sat_l(w,P,X,T,S,b,D,V) → ordinary_sat_l(D,V,E,J,C,H) →
    regular_sat_l(C,H,A,R,z) → keyGroup_sat_l(w,P,z,C,H,A,R,G) →
    Formula.satisfies_cardinalLessOrEqual_iff(G,w)⟫
end

def keyCount : Sentence := ⟨keyCount_m,keyCount_m_freeClosed⟩

theoremₛ derives_keyCount : Derives ZFC keyCount := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  intro f
  apply (keyCount_sat_l I₀ z.1 (ZFC.models_zf_l z) (⟨Fin.elim0,f⟩ : Env N 0)).mpr
  intro w P X T S b D V E J C H A R u G hw sys plain big group
  exact count_group z hw sys plain big group

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
