import Formalizations.UniversalNull.PrefixRandom
import Formalizations.UniversalNull.Preservation

/-! Transport the refinement join along a complete Boolean homomorphism.
Only finite patterns from the model index the join. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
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

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
variable {A₁ S₁ z₁ A₂ S₂ z₂ H₁ H₂ D₂ V₂ q₁ W₁ W₂ W₃ G₁ R₁ : M.Domain}

theoremₛ image_join (hw : M.IsOmega w) (power : pow P w) (random : Full_d pairs w P D V)
    (reg : Regular_d M D V A S z) (fin : Finite_d pairs w C) (grid : Bits_d M w C J o e)
    (hN : M.mem N w) (lay : Layout_d M P n N C) (ha : M.mem a w)
    (fn : M.IsSetFunctionFromTo pairs I C P)
    (box : BoxVal_d pairs w P D C J o e a I U) (hm : M.mem m w) (am : M.MemberSubset a m)
    (hom : BooleanZF.Cbh_d pairs A S z A₁ S₁ z₁ H₁) (uv : ent U v H₁) (hb : M.mem b A₁)
    (upper : ∀ E, Pattern_d pairs P C I a m E → ∀ x y, BoxVal_d pairs w P D C J o e m E x →
      ent x y H₁ → ent y b S₁) : ent v b S₁ := by
  obtainₛ K,cut := ⟪x ∈ A | ∃ E, pattern_sat_l(P,C,I,a,m,E) ∧ boxVal_sat_l(w,P,D,C,J,o,e,m,E,x)⟫ using pairs
  have sub : M.MemberSubset K A := fun x h => ((cut x).mp h).1
  have hu := hom.function.input_mem_of_pairMember uv
  have sup : BooleanZF.Bsup_d pairs A S K U := by
    refine ⟨hu,?_,?_⟩
    · intro x hx
      obtain_dep ⟨xa,E,pat,Y,ev',yx⟩ := (cut x).mp hx
      obtain_dep ⟨X,ev,xu⟩ := box
      have my := meas_open Z hw power (open_of_clopen (event_clopen Z hw fin grid hN lay hm ev'))
      exact (reg.2.2 x U).mpr ⟨xa,hu,(represents_order Z hw random my yx xu).mpr
        (almost_incl Z hw P (event_sub Z am ev ev' pat.1))⟩
    intro s hs ub
    exact value_join Z hw power random reg fin grid hN lay ha fn hu box hm am hs
      (fun E pat x hx val => ub x ((cut x).mpr ⟨hx,E,pat,val⟩))
  apply (hom.sup K U v sub sup uv).2 b hb
  intro x y hx xy
  obtain_dep ⟨_,E,pat,val⟩ := (cut x).mp hx
  exact upper E pat x y val xy

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate RandomBoxes_d / randomBoxes_m () bound in M using K₀ :=
  ⟪∀ w P, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    ∃ D V A S z, RandomInput.full_sat_l(w,P,D,V) ∧ regular_sat_l(D,V,A,S,z) ∧
      BooleanZF.cba_sat_l(A,S,z) ∧ ∀ C, finite_sat_l(w,C) → ∃ J o e, bits_sat_l(w,C,J,o,e) ∧
      ∀ n, ∀ N ∈ w, layout_sat_l(P,n,N,C) → ∀ a ∈ w, ∀ I,
      Formula.satisfies_isFunctionFromTo_iff(I,C,P) →
        ∃ U ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(U,z) ∧ boxVal_sat_l(w,P,D,C,J,o,e,a,I,U) ∧
          ∀ m ∈ w, a ⊆ m → ∃ L, finite_sat_l(w,L) ∧
            (∀ E, E ∈ L ↔ pattern_sat_l(P,C,I,a,m,E)) ∧
            (∀ E ∈ L, ∃ v ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(v,z) ∧
              boxVal_sat_l(w,P,D,C,J,o,e,m,E,v) ∧ entry_sat_l(v,U,S)) ∧
            ∀ b ∈ A, (∀ E ∈ L, ∀ v ∈ A, boxVal_sat_l(w,P,D,C,J,o,e,m,E,v) → entry_sat_l(v,b,S)) →
              entry_sat_l(U,b,S)⟫

theoremₛ randomBoxes_in_model : RandomBoxes_d pairs := by
  intro w P hw power
  obtain_dep ⟨D,V,random⟩ := full_order Z hw power
  obtain_dep ⟨A,S,z,fam,empty,order,big⟩ := ropen_completion_l zf random.2.2.1
  have reg : Regular_d M D V A S z := ⟨fam,empty,order⟩
  refine ⟨D,V,A,S,z,random,reg,big,?_⟩
  intro C fin
  obtain_dep ⟨J,o,e,grid⟩ := bits Z hw fin
  refine ⟨J,o,e,grid,?_⟩
  intro n N hN lay a ha I fn
  obtain_dep ⟨U,hu,ne,box⟩ := event_value Z hw power random reg fin grid hN lay ha fn
  refine ⟨U,hu,ne,box,?_⟩
  intro m hm am
  obtain_dep ⟨L,fl,pat⟩ := patterns Z hw hm fin P I a
  refine ⟨L,fl,pat,?_,?_⟩
  · intro E he
    have p := (pat E).mp he
    obtain_dep ⟨v,hv,nv,Y,ev',yv⟩ := event_value Z hw power random reg fin grid hN lay hm p.1.1
    obtain_dep ⟨X,ev,xu⟩ := box
    have my := meas_open Z hw power (open_of_clopen (event_clopen Z hw fin grid hN lay hm ev'))
    exact ⟨v,hv,nv,⟨Y,ev',yv⟩,(order v U).mpr ⟨hv,hu,(represents_order Z hw random my yv xu).mpr
      (almost_incl Z hw P (event_sub Z am ev ev' p.1))⟩⟩
  intro b hb upper
  exact value_join Z hw power random reg fin grid hN lay ha fn hu box hm am hb
    (fun E h => upper E ((pat E).mpr h))

def randomBoxes : Sentence := ⟨randomBoxes_m,randomBoxes_m_freeClosed⟩

theoremₛ derives_randomBoxes : Derives ZFC randomBoxes := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (randomBoxes_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (randomBoxes_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
