import Formalizations.UniversalNull.ClosedCores
import Formalizations.UniversalNull.DiagonalAbsolute

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal

variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (hw : M.IsOmega w) (py : pow P w) (nat : N₀.IsOmega (ι w)) {P' : N₀.Domain}
    (py' : N₀.IsPowerSetOf P' (ι w))
local_alias "tar" => kpair_interpretation_l N₀ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "member" => image_member_l ι inj all
local_alias "mv" => move Z Z' ι inj all hw nat
variable {A' B' C' X' Y' U' D' E' F' G' H' I' V' W' S' R' K' J' L' Q' z' o' a' b' c' g' r' s' t' x' y' : N₀.Domain}

include Z Z' inj all hw py nat py' in
theoremₛ reopen_error (err : Error_d pairs w P k U) (hk : M.mem k w) :
    ∃ O, Reopen_d N₀ (ι w) P' (ι P) (ι U) O ∧ Error_d tar (ι w) P' (ι k) O := by
  obtain ⟨O,cut,op⟩ := reopen Z' (ι w) P' (ι P) (ι U)
  refine ⟨O,cut,op,?_⟩
  intro C' cl co
  obtain ⟨C,cc,tr⟩ := old_clopen Z Z' ι inj all hw nat py py' cl
  apply (check_tiny Z Z' ι inj all hw nat py cc.1 tr hk).mpr
  apply err.2 C cc
  intro x xc
  obtain ⟨_,n,_,inside⟩ := (cut _).mp (co _ ((tr _ (cc.1 _ xc)).mpr xc))
  exact (member).mp (inside _ ((member).mpr (cc.1 _ xc)) (agree_self n _))

include Z inj all hw py in
theoremₛ cores_disjoint (book : ClosedBook_d M w P K)
    (a : Cores_d N₀ (ι w) P' (ι K) (ι X) X') (b : Cores_d N₀ (ι w) P' (ι K) (ι Y) Y')
    (dis : ∀ x, M.mem x X → ¬ M.mem x Y) :
    ∀ t, N₀.mem t X' → ¬ N₀.mem t Y' := by
  intro t tx ty
  obtain ⟨_,u,uk,ux,tree⟩ := (a _).mp tx
  obtain ⟨_,v,vk,vy,tree'⟩ := (b _).mp ty
  obtain ⟨A,ak,rfl⟩ := (all K _).mp uk
  obtain ⟨B,bk,rfl⟩ := (all K _).mp vk
  have ax := (image_subset_iff_l ι inj all).mp ux
  have by' := (image_subset_iff_l ι inj all).mp vy
  obtain ⟨n,hn,no⟩ := compact_apart Z hw py ((book _).mp ak) ((book _).mp bk)
    (fun x xa xb => dis x (ax x xa) (by' x xb))
  obtain ⟨x,hx,tx⟩ := tree _ ((member).mpr hn)
  obtain ⟨y,hy,ty⟩ := tree' _ ((member).mpr hn)
  obtain ⟨i,hi,rfl⟩ := (all A _).mp hx
  obtain ⟨j,hj,rfl⟩ := (all B _).mp hy
  exact no _ hi _ hj ((old_agree ι inj all).mp (link (CantorMass.flip tx) ty))

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
