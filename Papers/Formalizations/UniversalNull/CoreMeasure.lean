import Formalizations.UniversalNull.CoreSandwich

/-! The reinterpreted event is measurable on the full new Cantor
space and depends modulo null sets only on its old measure class. -/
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

variable (book : ClosedBook_d M w P K)
include Z Z' inj all hw py nat py' book

theoremₛ core_approx (a : Cores_d N₀ (ι w) P' (ι K) (ι X) X')
    (hk : M.mem k w) (eu : Error_d pairs w P k U) (cl : Clopen_d M w P C)
    (out : CantorMass.Outside_d M U X C) :
    ∃ O C', Error_d tar (ι w) P' (ι k) O ∧ Clopen_d N₀ (ι w) P' C' ∧
      CantorMass.Outside_d N₀ O X' C' ∧ ∀ y, M.mem y P → (N₀.mem (ι y) C' ↔ M.mem y C) := by
  obtain ⟨O,cut,err⟩ := reopen_error Z Z' ι inj all hw py nat py' eu hk
  obtain ⟨C',ex⟩ := expand Z' (ι w) P' (ι C)
  have dense := ((checked_law Z Z' ι inj all hw py).2 P' py').1
  obtain ⟨cl',tr⟩ := expand_clopen Z' nat dense (check_clopen ι inj all cl) ex
  have near := core_sandwich Z Z' ι inj all hw py nat py' book eu.1 cut cl ex a a
    (fun y yx yu => (out y yu).mp yx) (fun y yc yu => (out y yu).mpr yc)
  exact ⟨O,C',err,cl',fun x h => ⟨(near x h).1,(near x h).2⟩,
    fun y yp => (tr _ ((member).mpr yp)).trans (member)⟩

theoremₛ core_meas (a : Cores_d N₀ (ι w) P' (ι K) (ι X) X')
    (mx : Meas_d pairs w P X) : Meas_d tar (ι w) P' X' := by
  refine ⟨fun _ h => ((a _).mp h).1,?_⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := (all w _).mp hj
  obtain ⟨U,C,eu,cl,out⟩ := mx.2 i hi
  obtain ⟨O,C',err,cl',out',_⟩ := core_approx Z Z' ι inj all hw py nat py' book a hi eu cl out
  exact ⟨O,C',err,cl',out'⟩

theoremₛ core_almost (a : Cores_d N₀ (ι w) P' (ι K) (ι X) X')
    (b : Cores_d N₀ (ι w) P' (ι K) (ι Y) Y') (my : Meas_d pairs w P Y)
    (le : Almost_d pairs w P X Y) : Almost_d tar (ι w) P' X' Y' := by
  intro k hk
  obtain ⟨i,hi,rfl⟩ := (all w _).mp hk
  obtain ⟨j,sj,hj⟩ := hw.1.2 i hi
  obtain ⟨U,C,eu,cl,out⟩ := my.2 j hj
  obtain ⟨V,ev,inside⟩ := le j hj
  obtain ⟨E,ee,un⟩ := error_add Z hw py hj sj.predecessor_mem eu ev
  obtain ⟨O,cut,err⟩ := reopen_error Z Z' ι inj all hw py nat py' ee hi
  obtain ⟨C',ex⟩ := expand Z' (ι w) P' (ι C)
  have off {x} (h : ¬ M.mem x E) := out x (fun xu => h ((un _).mpr (.inl xu)))
  have near := core_sandwich Z Z' ι inj all hw py nat py' book ee.1 cut cl ex a b
    (fun x xx xe => (off xe).mp (Classical.byContradiction (fun h =>
      xe ((un _).mpr (.inr (inside _ xx h)))))) (fun _ xc xe => (off xe).mpr xc)
  refine ⟨O,err,?_⟩
  intro x xx xy
  by_contra xo
  exact xy ((near x xo).2 ((near x xo).1 xx))

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
