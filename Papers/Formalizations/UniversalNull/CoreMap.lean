import Formalizations.UniversalNull.VaryingOccurrence
import Formalizations.UniversalNull.WeakRecompletion
import Formalizations.UniversalNull.ChargeInjection

/-! The canonical finite Boolean map between two random completions starts with the old graph of all measurable representatives. Reopening by closed cores is independent of the representative. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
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
open Mesh Birth RandomInput Forest Insertion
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


def CoreImage (w P D K : M.Domain) (P' D' : N₀.Domain) (a : M.Domain) (b' : N₀.Domain) : Prop :=
  ∃ X X', Meas_d pairs w P X ∧ RandomInput.Represents_d pairs w P D X a ∧
    Cores_d N₀ (ι w) P' (ι K) (ι X) X' ∧ RandomInput.Represents_d tar (ι w) P' D' X' b'

local_alias "lifted" => CoreImage Z Z' ι w P D K P' D'
include Z Z' inj all hw py nat py' random rand' book

theoremₛ lifted_order (ax : lifted a x') (cy : lifted c y') (le : M.MemberSubset a c) :
    N₀.MemberSubset x' y' := by
  obtain_dep ⟨X,X',mx,xa,cx,rx⟩ := ax
  obtain_dep ⟨Y,Y',my,yc,cy,ry⟩ := cy
  have sub := (represents_order Z hw random mx xa yc).mp le
  exact (represents_order Z' nat rand' (core_meas Z Z' ι inj all hw py nat py' book cx mx) rx ry).mpr
    (core_almost Z Z' ι inj all hw py nat py' book cx cy my sub)

include reg reg' in
theoremₛ core_map :
    ∃ L', N₀.IsSetFunctionFromTo tar L' (ι B) B' ∧
      ∀ a, M.mem a B → ∀ x', Entry_d N₀ (ι a) x' L' ↔ lifted a x' := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ E,un := ⟪B ∪ Q⟫
  obtainₛ G,graph,rel := ⟪a,X ∈ E | a ∈ B ∧ CantorMass.meas_sat_l(w,P,X) ∧
    RandomInput.represents_sat_l(w,P,D,X,a)⟫ using pairs
  let B₀ := ι B
  let K₀ := ι K
  let G₀ := ι G
  let w₀ := ι w
  have read a (ha : M.mem a B) x' : (∃ X X', Entry_d N₀ (ι a) X G₀ ∧
      Cores_d N₀ w₀ P' K₀ X X' ∧ RandomInput.Represents_d tar w₀ P' D' X' x') ↔ lifted a x' := by
    constructor
    · rintro ⟨U,X',gu,core,rep⟩
      obtain_dep ⟨b,X,bx,eq,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all gu
      obtain rfl := inj eq
      obtain ⟨_,_,_,mx,xa⟩ := (rel _ _).mp bx
      exact ⟨X,X',mx,xa,core,rep⟩
    rintro ⟨X,X',mx,xa,core,rep⟩
    exact ⟨ι X,X',(edge _ _ _).mp ((rel _ _).mpr ⟨(un _).mpr (.inl ha),
      (un _).mpr (.inr ((pq _).mpr mx.1)),ha,mx,xa⟩),core,rep⟩
  obtainₛ L',ff,law := ⟪a ∈ B₀ ↦ x ∈ B' | ∃ U Y, entry_sat_l(a,U,G₀) ∧
    cores_sat_l(w₀,P',K₀,U,Y) ∧ RandomInput.represents_sat_l(w₀,P',D',Y,x)⟫ using tar
  case total =>
    intro a ha
    obtain_dep ⟨a,oldA,rfl⟩ := (all _ _).mp ha
    obtain_dep ⟨X,mx,xa⟩ := open_represents Z hw random ((reg.1 _).mp oldA)
    obtain_dep ⟨X',cx⟩ := cores Z' w₀ P' K₀ (ι X)
    obtain_dep ⟨v,_,rep⟩ := event_of_meas Z' nat rand' (core_meas Z Z' ι inj all hw py nat py' book cx mx.1)
    exact ⟨v,(read a oldA v).mpr ⟨X,X',mx.1,xa,cx,rep⟩⟩
  case unique =>
    intro a ha x y hx hy
    obtain_dep ⟨a,oldA,rfl⟩ := (all _ _).mp ha
    have ax := (read a oldA _).mp hx
    have ay := (read a oldA _).mp hy
    exact Z'.1.eq_of_same_members x y (fun i =>
      ⟨lifted_order Z Z' ι inj all hw py nat py' random rand' book ax ay (fun _ h => h) i,
       lifted_order Z Z' ι inj all hw py nat py' random rand' book ay ax (fun _ h => h) i⟩)
  case bound =>
    intro a x ha h
    obtain_dep ⟨a,oldA,rfl⟩ := (all _ _).mp ha
    obtain_dep ⟨X,X',mx,_,cx,rx⟩ := (read a oldA _).mp h
    exact (reg'.1 _).mpr (represents_open Z' nat rand' (core_meas Z Z' ι inj all hw py nat py' book cx mx) rx)
  exact ⟨L',ff,fun a ha x' => (law _ _).trans
    ((and_iff_right ((member).mpr ha)).trans (read a ha x'))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
