import Formalizations.UniversalNull.EventAccuracy
import Formalizations.UniversalNull.DiagonalOldClopen
import Formalizations.UniversalNull.FairProbability

/-! Two fair charges on different Cantor spaces agree on corresponding
clopens. The definition of the clopen in the extension may use new parameters. -/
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
theoremₛ clopen_transport (fair : Fair_d pairs w P D B S z g) (fair' : Fair_d tar (ι w) P' D' B' S' z' g')
    (sub : M.MemberSubset X P) (cl : Clopen_d N₀ (ι w) P' X')
    (tr : ∀ x, M.mem x P → (N₀.mem (ι x) X' ↔ M.mem x X))
    (xa : Represents_d pairs w P D X a) (xa' : Represents_d tar (ι w) P' D' X' a')
    (ar : ent a r g) (ar' : Entry_d N₀ a' r' g') (m : Mesh Z hw) :
    Near ((mv) (digit (fair.1.2.1 _ _ ar).1 m)) (digit (fair'.1.2.1 _ _ ar').1 ((mv) m)) ((mv) 1) := by
  obtain ⟨np,n',hn',dec'⟩ := cl
  obtain ⟨n,hn,rfl⟩ := (all w _).mp hn'
  have dense := ((checked_law Z Z' ι inj all hw py).2 P' py').1
  have dec : Decided_d M P X n := by
    intro x hx y hy xy
    exact (tr _ hy).mp (dec' _ ((tr _ (sub _ hx)).mpr hx) _ (dense.1 _ ((member).mpr hy))
      ((old_agree ι inj all).mpr xy))
  obtain ⟨A,wa⟩ := words Z n X
  obtainₛ W,pw := ⟪𝒫(n)⟫
  have pw' := RandomCode.finite_power Z Z' ι inj all hw nat ⟨n,hn,CantorMass.refl Z n⟩ pw
  have wa' := check_words Z Z' ι inj all hw nat py sub tr hn wa
  have fw := small_words Z hw hn pw
  have fw' := small_words Z' nat hn' pw'
  have fa := words_finite Z hw hn wa
  have aw : M.MemberSubset A W := fun x h => (pw _).mpr ((wa x).mp h).2
  have hr := (fair.1.2.1 _ _ ar).1
  have hr' := (fair'.1.2.1 _ _ ar').1
  obtain ⟨j,ej⟩ := move_onto Z Z' ι inj all hw nat (digit hr' ((mv) m))
  have mj : Entry_d N₀ (ι m.val) (ι j.val) r' := by
    have h := digit_entry hr' ((mv) m)
    rw [← ej] at h
    exact h
  have a₁ := fair.2.2 _ _ _ ar sub xa _ hn dec _ _ wa pw _ _ (digit_entry hr m)
  have a₂ := reflect_band Z Z' ι inj all hw nat m j fw fw' aw
    (fair'.2.2 _ _ _ ar' np xa' _ hn' dec' _ _ wa' pw' _ _ mj)
  rw [← ej]
  apply move_near
  have lo := ((within_iff m (digit hr m) fw fa aw).mp a₁).2
  have hi := ((within_iff m j fw fa aw).mp a₂).2
  have pos := cube_positive Z hw pw fw
  exact ⟨le_of_mul_le_mul_right (le_trans lo.1 hi.2) pos,le_of_mul_le_mul_right (le_trans hi.1 lo.2) pos⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
