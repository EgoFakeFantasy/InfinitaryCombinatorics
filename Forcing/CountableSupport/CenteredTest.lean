import CenteredGuess
import CantorNumbers

/-! Prefix guesses give geometric null tests in the ambient Cantor space. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Centered
open Bounding
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j o α β δ γ κ τ σ θ ν ρ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

open CantorMass

section
variable (M : Structure.{u})

/-- The code g guesses a prefix of x of length i+1 for cofinally many i.
This predicate can be read again in later extensions. -/
set_predicate PrefixHit_d / prefixHit_m (w E g x) in M :=
  ⟪∀ n ∈ w, ∃ i ∈ w, n ∈ i ∧ ∃ m t a, Formula.satisfies_isSuccessor_iff(m,i) ∧
    entry_sat_l(t,a,E) ∧ entry_sat_l(i,a,g) ∧ CantorMass.agree_sat_l(m,t,x)⟫

set_predicate Predicted_d / predicted_m (w P E g X) in M :=
  ⟪∀ x, x ∈ X ↔ x ∈ P ∧ prefixHit_sat_l(w,E,g,x)⟫
end

/-- At each length the decoder contributes at most one basic
cylinder. Invalid code numbers are ignored. -/
theoremₛ null_test (hw : M.IsOmega w) (power : pow P w)
    (names : M.IsSetInjectionFromTo pairs E B w)
    (fg : M.IsSetFunctionFromTo pairs g w w) (law : Predicted_d M w P E g X) :
    Null_d pairs w P X := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ W,un := ⟪w ∪ Q⟫
  obtainₛ F,graph,edge := ⟪i,U ∈ W | ∃ m t a, Formula.satisfies_isSuccessor_iff(m,i) ∧
    entry_sat_l(t,a,E) ∧ entry_sat_l(i,a,g) ∧ tube_sat_l(P,m,t,U)⟫ using pairs
  have series : Series pairs w P F := by
    constructor
    · intro i U V _ iu iv
      obtain_dep ⟨_,_,m,t,a,mi,ta,ia,c⟩ := (edge i U).mp iu
      obtain_dep ⟨_,_,l,r,b,li,rb,ib,d⟩ := (edge i V).mp iv
      have eq := mi.eq Z.1 li
      have eq' := fg.1.2 i a b ia ib
      subst l b
      have eq := names.2 t r a ta rb
      subst r
      exact Z.1.eq_of_same_members U V fun x => (c x).trans (d x).symm
    · intro i U hi iu
      obtain_dep ⟨_,_,m,t,_,mi,_,_,c⟩ := (edge i U).mp iu
      obtain_dep ⟨l,li,hl⟩ := hw.1.2 i hi
      have eq := mi.eq Z.1 li
      subst l
      exact open_of_clopen (clopen_tube hl c)
    intro i m U _ mi hm iu
    obtain_dep ⟨_,_,l,t,_,li,_,_,c⟩ := (edge i U).mp iu
    have eq := mi.eq Z.1 li
    subst l
    exact light Z P (tube_bits Z hw power hm (fun _ h => h) (CantorMass.refl Z m) c)
  apply limsup_null Z hw power series (fun x hx => ((law x).mp hx).1)
  intro x hx n hn
  obtain ⟨xp,hit⟩ := (law x).mp hx
  obtain_dep ⟨i,hi,ni,m,t,a,mi,ta,ia,tx⟩ := hit n hn
  obtain_dep ⟨U,c⟩ := tube Z P m t
  have uq := (pq U).mpr (fun y h => ((c y).mp h).1)
  have late : ¬ M.mem i n := fun e =>
    KP.mem_irrefl_d kp i (((hw.isOrdinal kp).mem hi).transitive n ni i e)
  exact ⟨i,hi,late,U,(edge i U).mpr ⟨(un i).mpr (.inl hi),(un U).mpr (.inr uq),
    m,t,a,mi,ta,ia,c⟩,(c x).mpr ⟨xp,tx⟩⟩

theoremₛ null_cover (hw : M.IsOmega w) (power : pow P w)
    (names : M.IsSetInjectionFromTo pairs E B w)
    (family : ∀ g, M.mem g Y → M.IsSetFunctionFromTo pairs g w w)
    (ord : M.IsOrdinal k) (size : card Y k)
    (predict : ∀ x, M.mem x P → ∃ g, M.mem g Y ∧ PrefixHit_d M w E g x) :
    ∃ A, card A k ∧ Cover_d pairs w P A := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ f,fn,read := ⟪g ∈ Y ↦ X ∈ Q | predicted_sat_l(w,P,E,g,X)⟫ using pairs
  case total =>
    intro g _
    obtainₛ X,cut := ⟪x ∈ P | prefixHit_sat_l(w,E,g,x)⟫
    exact ⟨X,cut⟩
  case unique =>
    intro g _ X A a b
    exact Z.1.eq_of_same_members X A (fun x => (a x).trans (b x).symm)
  case bound => exact fun _ X _ h => (pq X).mpr fun x e => ((h x).mp e).1
  obtainₛ A,ran := ⟪ranₛ(f)⟫
  refine ⟨A,small_range Z ord size fn.1 fn.2.1 ran,?_,?_⟩
  · intro X hx
    obtain_dep ⟨g,gx⟩ := (ran X).mp hx
    obtain ⟨gy,law⟩ := (read g X).mp gx
    exact null_test Z hw power names (family g gy) law
  intro x hx
  obtain_dep ⟨g,gy,hit⟩ := predict x hx
  obtain_dep ⟨X,_,gx⟩ := fn.2.2 g gy
  exact ⟨X,(ran X).mpr ⟨g,gx⟩,(((read g X).mp gx).2 x).mpr ⟨hx,hit⟩⟩

end Centered
end InfinitaryCombinatorics.CountableSupport
