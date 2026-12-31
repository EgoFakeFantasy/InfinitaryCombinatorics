import Formalizations.UniversalNull.ClopenTransport
import Formalizations.UniversalNull.CoreMeasure

/-! Absoluteness of the price of an old event under reinterpretation.
Both charges live on their respective full random algebras. -/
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

variable (random : Full_d pairs w P D V)
    (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)
    (data : CellPrice_d pairs w P D B S z g)
    (rand' : Full_d tar (ι w) P' D' V') (reg' : Forest.Regular_d N₀ D' V' B' S' z')
    (alg' : BooleanZF.Cba_d tar B' S' z') (data' : CellPrice_d tar (ι w) P' D' B' S' z' g')
variable (book : ClosedBook_d M w P K)
include Z Z' inj all hw py nat py' random reg alg data rand' reg' alg' data' book

theoremₛ core_price (mx : Meas_d pairs w P X) (core : Cores_d N₀ (ι w) P' (ι K) (ι X) X')
    (xa : Represents_d pairs w P D X a) (xa' : Represents_d tar (ι w) P' D' X' a')
    (ar : ent a r g) (ar' : Entry_d N₀ a' r' g') : ValueEq_d N₀ (ι r) r' := by
  have hr := (data.1.2.1 _ _ ar).1
  have hs := (data'.1.2.1 _ _ ar').1
  have hr' := transfer_real Z Z' ι inj all hw nat hr
  let L : Mesh Z hw := (1+1)+(1+1)
  apply from_near hr' hs ((mv) L + (mv) 1 + ((1+1)+(1+1)))
  intro p
  obtain_dep ⟨m,rfl⟩ := move_onto Z Z' ι inj all hw nat p
  rw [moved_digit Z Z' ι inj all hw nat m (digit hr m) hr' ((edge _ _ _).mp (digit_entry hr m))]
  obtain ⟨U,C,eu,cl,out⟩ := mx.2 _ (m+1+1+1+1).mem
  obtain ⟨O,C',eo,cl',out',tr⟩ := core_approx Z Z' ι inj all hw py nat py' book core
    (m+1+1+1+1).mem eu cl out
  have mc := meas_open Z hw py (open_of_clopen cl)
  have mc' := meas_open Z' nat py' (open_of_clopen cl')
  obtain ⟨b,op,cb⟩ := event_of_meas Z hw random mc
  obtain ⟨b',op',cb'⟩ := event_of_meas Z' nat rand' mc'
  obtain ⟨_,_,fg⟩ := data.1.1
  obtain ⟨_,_,fg'⟩ := data'.1.1
  obtain ⟨s,_,bs⟩ := fg.2.2 _ ((reg.1 _).mpr op)
  obtain ⟨s',_,bs'⟩ := fg'.2.2 _ ((reg'.1 _).mpr op')
  have left := move_near Z Z' ι inj all hw nat
    (event_accuracy Z hw random reg alg data mx mc xa cb ar bs m eu out)
  have middle := clopen_transport Z Z' ι inj all hw py nat py' (fair_of_cell Z hw random reg alg data)
    (fair_of_cell Z' nat rand' reg' alg' data') cl.1 cl' tr cb cb' bs bs' m
  have eo' : Error_d tar (ι w) P' ((mv) m+1+1+1+1).val O := by
    have eq : (mv) (m+1+1+1+1) = (mv) m+1+1+1+1 := by
      simp only [move_add,move_one]
    rw [← eq]
    exact eo
  have mx' := core_meas Z Z' ι inj all hw py nat py' book core mx
  have right := event_accuracy Z' nat rand' reg' alg' data' mx' mc' xa' cb' ar' bs' ((mv) m) eo' out'
  exact (left.trans middle).trans right.symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
