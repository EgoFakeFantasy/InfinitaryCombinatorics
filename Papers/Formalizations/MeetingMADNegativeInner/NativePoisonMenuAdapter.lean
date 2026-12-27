import Formalizations.MeetingMADNegativeInner.NativeTreePoison

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (M : Structure.{u}) in
set_predicate NativeMenuRow_d / nativeMenuRow_m (F i R) in M :=
  ⟪∀ B, B ∈ R ↔ entry_sat_l(i,B,F)⟫

variable {w A U K D S T s h F : M.Domain}

/-- Convert the exact old finite-menu relation to an actual row-family
function, with literal membership and the original finite width. -/
theoremₛ native_menu_row_table (hw : M.IsOmega w)
    (kf : M.IsSetFunctionFromTo pairs K w w)
    (hf : M.IsSetFunctionFromTo pairs h w w)
    (menu : PacketMenus.Menu_d pairs w K h F) :
    ∃ P G, M.IsSetFunctionFromTo pairs G w P ∧
      (∀ i R, Entry_d M i R G → NativeMenuRow_d M F i R) ∧
      ∀ i k b R, Entry_d M i k K → Entry_d M i b h → Entry_d M i R G →
        M.CardinalLessOrEqual pairs R b ∧ ∀ B, M.mem B R → M.MemberSubset B k := by
  obtain_dep ⟨V,vpow⟩ := ZF.exists_powerSet zf w
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf V
  have sub i k B (ik : Entry_d M i k K) (iB : Entry_d M i B F) : M.MemberSubset B k := by
    obtain_dep ⟨p,pair,pF⟩ := iB
    obtain_dep ⟨j,jw,C,m,pair',jm,cm⟩ := menu.1 p pF
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact (kf.1.2 i m k jm ik) ▸ cm
  let ρ := (Definable.nilEnv F).push F
  let φ : BinarySchema 1 := {code := closedₛ nativeMenuRow_m (.bound 2) (.bound 1) .newest}
  have read i R : φ.denote ρ i R ↔ NativeMenuRow_d M F i R :=
    readₛ nativeMenuRow_sat_l M Z.1 ((ρ.push i).push R) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,gf,book⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := P) (by
    intro i iw
    obtain_dep ⟨b,_,ib⟩ := hf.2.2 i iw
    obtain_dep ⟨R,law,_⟩ := menu.2 i b ib
    obtain_dep ⟨k,kw,ik⟩ := kf.2.2 i iw
    have RV : M.MemberSubset R V := fun B br => (vpow B).mpr
      (fun x hx => (hw.isOrdinal kp).transitive k kw x (sub i k B ik ((law B).mp br) x hx))
    exact ⟨R,(pow R).mpr RV,(read i R).mpr law⟩)
  refine ⟨P,G,gf,fun i R ir => (read i R).mp (book i R ir),?_⟩
  intro i k b R ik ib ir
  obtain_dep ⟨R',law,bd⟩ := menu.2 i b ib
  have law' := (read i R).mp (book i R ir)
  have e := Z.1.eq_of_same_members R' R (fun B => (law B).trans (law' B).symm)
  exact ⟨e ▸ bd,fun B br => sub i k B ik ((law' B).mp br)⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NativeRelationalPoison_d / nativeRelationalPoison_m (w A U K D T s h F a) in M using I :=
  ⟪a ∈ A ∧ ∀ x ∈ T, s ⊆ x → ∀ i ∈ w,
    Formula.satisfies_isFunctionFromTo_iff(x,i,D) →
    ∀ k r R b, entry_sat_l(i,k,K) → packetSuccRow_sat_l(w,D,T,x,R) →
      packetRow_sat_l(w,k,R) → minRich_sat_l(w,A,U,k,r,R) → entry_sat_l(i,b,h) →
      ∀ Q ∈ R, ∀ B, entry_sat_l(i,B,F) →
        localSplit_sat_l(B,r,b) ∨ indexedPoisonHit_sat_l(k,Q,B,a,i)⟫

/-- Same stronger condition theorem for the precise old menu relation
used by the native forcing/Laver transport, with no extra table input. -/
theoremₛ native_tree_poison_menus
    (hw : M.IsOmega w) (sel : NativeSelective pairs w A U)
    (fam : MadFamily_d pairs w A) (ram : RawHomFinite_d pairs w U)
    (alphabet : PacketAlphabet_d pairs w D) (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S T s)
    (kf : M.IsSetFunctionFromTo pairs K w w)
    (hb : DyadicBudget_d pairs w h)
    (menu : PacketMenus.Menu_d pairs w K h F) :
    ∃ Q a, BudgetTree_d pairs w A U K D S Q s ∧ M.MemberSubset Q T ∧
      NativeRelationalPoison_d pairs w A U K D Q s h F a := by
  obtain_dep ⟨P,G,gf,row,bd⟩ := native_menu_row_table Z hw kf hb.1 menu
  obtain_dep ⟨Q,a,qt,sub,poison⟩ := native_tree_poison Z hw sel fam ram alphabet space tree kf hb gf bd
  refine ⟨Q,a,qt,sub,poison.1,?_⟩
  intro x xQ sx i iw fx k r R b ik rr card mr ib Q' qR B iB
  obtain_dep ⟨Menus,_,im⟩ := gf.2.2 i iw
  exact poison.2 x xQ sx i k r R b Menus ⟨iw,fx,ik,rr,card,mr,ib,im⟩ Q' qR B ((row i Menus im B).mpr iB)

#print axioms native_tree_poison_menus
end Formalizations.MeetingMADNegativeInner
