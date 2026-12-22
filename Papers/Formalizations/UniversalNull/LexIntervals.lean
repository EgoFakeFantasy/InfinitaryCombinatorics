import Formalizations.UniversalNull.LexCuts

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)

include Z

include hw in
theoremₛ cuts_nested (a : Start_d M w P A) (b : Start_d M w P B) (cx : M.mem x A)
    (nx : ¬ M.mem x B) : M.MemberSubset B A := by
  intro y by'
  exact Classical.byContradiction fun ny =>
    opposite Z (hw.isOrdinal kp) (a.2 x cx y (b.1.1 _ by') ny) (b.2 y by' x (a.1.1 _ cx) nx)

include hw in
theoremₛ chain (a : Start_d M w P A) (b : Start_d M w P B) :
    M.MemberSubset A B ∨ M.MemberSubset B A := by
  by_cases h : M.MemberSubset B A
  · exact .inr h
  exact .inl fun _ cx => Classical.byContradiction fun nx => h (cuts_nested Z hw a b cx nx)

include hw in
theoremₛ prefix_interval (hn : M.mem n w) (_hx : M.mem x P) :
    ∃ A B, Start_d M w P A ∧ Start_d M w P B ∧
      ∀ y, M.mem y P → (Agree_d M n x y ↔ M.mem y B ∧ ¬ M.mem y A) := by
  have on := (hw.isOrdinal kp).mem hn
  obtainₛ A,left := ⟪y ∈ P | earlier_sat_l(n,y,x)⟫
  obtainₛ B,right := ⟪y ∈ P | earlier_sat_l(n,y,x) ∨ CantorMass.agree_sat_l(n,x,y)⟫
  have widen {r s} (e : Earlier_d M n r s) : Earlier_d M w r s := by
    obtain ⟨i,hi,h⟩ := e
    exact ⟨i,(hw.isOrdinal kp).transitive n hn i hi,h⟩
  have da : Decided_d M P A n := fun y ay z zp yz => (left z).mpr
    ⟨zp,earlier_left on (flip yz) ((left y).mp ay).2⟩
  have db : Decided_d M P B n := by
    intro y by' z zp yz
    refine (right z).mpr ⟨zp,?_⟩
    exact (((right _).mp by').2).imp (earlier_left on (flip yz)) (fun h => link h yz)
  refine ⟨A,B,⟨⟨fun y ay => ((left _).mp ay).1,n,hn,da⟩,?_⟩,
    ⟨⟨fun y by' => ((right _).mp by').1,n,hn,db⟩,?_⟩,?_⟩
  · intro y ay z zp nz
    rcases first_bit Z on (fun h => nz (da _ ay _ zp h)) with yz|zy
    · exact widen yz
    exact (nz ((left _).mpr ⟨zp,earlier_trans Z on zy ((left _).mp ay).2⟩)).elim
  · intro y by' z zp nz
    rcases first_bit Z on (fun h => nz (db _ by' _ zp h)) with yz|zy
    · exact widen yz
    apply False.elim
    apply nz
    refine (right _).mpr ⟨zp,.inl ?_⟩
    exact (((right _).mp by').2).elim (earlier_trans Z on zy) fun e => earlier_right on zy (flip e)
  intro y yp
  refine ⟨fun e => ⟨(right _).mpr ⟨yp,.inr e⟩,?_⟩,fun h =>
    ((right _).mp h.1).2.resolve_left fun g => h.2 ((left _).mpr ⟨yp,g⟩)⟩
  intro ay
  obtain ⟨i,hi,_,ny,ix⟩ := ((left _).mp ay).2
  exact ny ((e i hi).mp ix)

include hw py in
theoremₛ separate (hx : M.mem x P) (hy : M.mem y P)
    (eq : ∀ K, Start_d M w P K → (M.mem x K ↔ M.mem y K)) : x = y := by
  apply RandomInput.all_bits Z hw py hx hy
  intro n hn
  obtain ⟨A,B,a,b,read⟩ := prefix_interval Z hw hn hx
  apply (read y hy).mpr
  rw [← eq _ a,← eq _ b]
  exact (read x hx).mp (agree_self _ _)

theoremₛ cuts (w P : M.Domain) : ∃ C, Cuts_d M w P C := by
  obtainₛ C,cut := ⟪K ∈ 𝒫(P) | Laws.start_sat_l(w,P,K)⟫
  exact ⟨C,fun K => (cut K).trans ⟨And.right,fun a => ⟨a.1.1,a⟩⟩⟩

include hw py in
theoremₛ countable_cuts (cc : Cuts_d M w P C) : card C w := by
  obtain ⟨B,hb⟩ := book Z w P
  exact CantorMass.trans Z (CantorMass.inc Z (fun K k => (hb K).mpr ((cc K).mp k).1))
    (countable_book Z hw py hb)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
