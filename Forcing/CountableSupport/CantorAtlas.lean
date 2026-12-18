import CantorClosed
import MadBlockImage
import OldSlaloms

/-! Old prefix tables, new compact sets and the first uncountable covering number. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (J : kpair_convention_l.Interpretation M)

/-- A set of codes, not a set of ground-model closed sets. -/
set_predicate Atlas_d / atlas_m (w Y) in M using J :=
  ⟪∃ D W, (∀ t, t ∈ D ↔ t ⊆ w ∧ finite_sat_l(w,t)) ∧
    Formula.satisfies_isCartesianProduct_iff(W,w,D) ∧
    ∀ R, R ∈ Y ↔ R ⊆ W ∧ thin_sat_l(w,R)⟫

set_predicate Net_d / net_m (w Y) in M using J :=
  ⟪(∀ R ∈ Y, thin_sat_l(w,R)) ∧ ∀ x, x ⊆ w → ∃ R ∈ Y, path_sat_l(w,R,x)⟫
end

theoremₛ atlas (hw : M.IsOmega w) (power : pow P w)
    (cont : M.IsCardinalOf pairs c P) : ∃ Y, Atlas_d pairs w Y ∧ card Y c := by
  obtain_dep ⟨D,blocks,count⟩ := Mad.Blocks.space Z hw
  obtainₛ W,rect := ⟪w × D⟫ using pairs
  obtainₛ Q,pq := ⟪𝒫(W)⟫
  obtainₛ Y,cut := ⟪R ∈ Q | thin_sat_l(w,R)⟫ using pairs
  obtain_dep ⟨f,hf⟩ := ZF.countable_product_l pairs zf hw (refl Z w) count rect
  obtain_dep ⟨g,hg⟩ := ZF.power_injection_l pairs zf pq power hf
  obtain_dep ⟨l,hl⟩ := cont.2.symm zf pairs
  refine ⟨Y,⟨D,W,blocks,rect,?_⟩,trans Z (inc Z (fun R h => ((cut R).mp h).1))
    (trans Z ⟨g,hg⟩ ⟨l,hl.1⟩)⟩
  intro R
  exact (cut R).trans (and_congr (pq R) Iff.rfl)

/-- Interpret the bodies in the current universe, retaining the
cardinality estimate even if different codes have the same body. -/
theoremₛ compact_cover (hw : M.IsOmega w) (power : pow P w)
    (ord : M.IsOrdinal k) (size : card Y k) (net : Net_d pairs w Y) :
    ∃ A, card A k ∧ CompactCover_d pairs w P A := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ f,fn,read := ⟪R ∈ Y ↦ X ∈ Q | body_sat_l(w,P,R,X)⟫ using pairs
  case total => exact fun R _ => body Z w P R
  case unique =>
    intro R _ X B a b
    exact Z.1.eq_of_same_members X B (fun x => (a x).trans (b x).symm)
  case bound => exact fun _ X _ h => (pq X).mpr (closed_body h).1
  obtainₛ A,ran := ⟪ranₛ(f)⟫
  have good X (hx : M.mem X A) : Null_d pairs w P X ∧ Closed_d M w P X := by
    obtain_dep ⟨R,rx⟩ := (ran X).mp hx
    obtain ⟨ry,b⟩ := (read R X).mp rx
    exact ⟨null_body Z hw power (net.1 R ry) b,closed_body b⟩
  refine ⟨A,small_range Z ord size fn.1 fn.2.1 ran,⟨fun X h => (good X h).1,?_⟩,
    fun X h => (good X h).2⟩
  intro x hx
  obtain_dep ⟨R,ry,path⟩ := net.2 x ((power x).mp hx)
  obtain_dep ⟨X,_,rx⟩ := fn.2.2 R ry
  exact ⟨X,(ran X).mpr ⟨R,rx⟩,(((read R X).mp rx).2 x).mpr ⟨hx,path⟩⟩

theoremₛ cover_one (hw : M.IsOmega w) (power : pow P w)
    (one : M.IsHartogsNumber pairs k w) (size : card A k) (cov : Cover_d pairs w P A) :
    Cov_d pairs w P k := by
  refine ⟨one.isCardinal zf pairs,⟨A,size,cov⟩,?_⟩
  intro i hi B bi h
  exact proper Z hw power (countable_union Z hw power
    (trans Z bi ((one.2 i (one.1.mem hi)).mp hi)) h.1 h.2)

end CantorMass
end InfinitaryCombinatorics.CountableSupport
