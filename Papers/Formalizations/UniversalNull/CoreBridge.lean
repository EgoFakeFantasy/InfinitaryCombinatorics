import Formalizations.UniversalNull.CoreMap
import Formalizations.UniversalNull.CoreViews
import Formalizations.UniversalNull.Recompletion

/-! Closed cores induce an injective Boolean homomorphism preserving the coin probability. No completeness of the checked algebra is assumed. -/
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


local_alias "lifted" => CoreImage Z Z' ι w P D K P' D'
include Z Z' inj all hw py nat py' random reg alg rand' reg' alg' book

theoremₛ core_images_apart (ha : M.mem a B) (hc : M.mem c B)
    (ax : lifted a x') (cy : lifted c y') (dis : BooleanZF.Meet_d pairs B S a c z) :
    BooleanZF.Meet_d tar B' S' x' y' z' := by
  have get {a x'} (h : lifted a x') : N₀.mem x' B' := by
    obtain_dep ⟨X,X',mx,_,cx,rx⟩ := h
    exact (reg'.1 _).mpr (represents_open Z' nat rand' (core_meas Z Z' ι inj all hw py nat py' book cx mx) rx)
  have hx := get ax
  have hy := get cy
  obtain_dep ⟨X,Y,mx,my,xa,yc,raw⟩ := raw_disjoint Z hw random reg alg ha hc dis
  obtain_dep ⟨X',cx⟩ := cores Z' (ι w) P' (ι K) (ι X)
  obtain_dep ⟨Y',cy'⟩ := cores Z' (ι w) P' (ι K) (ι Y)
  obtain_dep ⟨s,_,xs⟩ := event_of_meas Z' nat rand' (core_meas Z Z' ι inj all hw py nat py' book cx mx)
  obtain_dep ⟨t,_,yt⟩ := event_of_meas Z' nat rand' (core_meas Z Z' ι inj all hw py nat py' book cy' my)
  have subx := lifted_order Z Z' ι inj all hw py nat py' random rand' book ax
    (show lifted a s from ⟨X,X',mx,xa,cx,xs⟩) (fun _ h => h)
  have suby := lifted_order Z Z' ι inj all hw py nat py' random rand' book cy
    (show lifted c t from ⟨Y,Y',my,yc,cy',yt⟩) (fun _ h => h)
  obtain_dep ⟨u,m⟩ := alg'.meet _ _ hx hy
  suffices u = z' from this ▸ m
  apply Classical.byContradiction
  intro nz
  obtain_dep ⟨d,du⟩ := nonempty_open Z' reg' nz
  obtain ⟨dx,dy⟩ := (ropen_meet_values_l (ZFC.models_zf_l Z') reg'.1 reg'.2.2 alg'.toBoolean_d hx hy m _).mp du
  obtain ⟨hd,lx⟩ := (xs _).mp (subx _ dx)
  obtain_dep ⟨v,vx,vy⟩ := common_point Z' nat rand' hd lx ((yt _).mp (suby _ dy)).2
  exact cores_disjoint Z ι inj all hw py book cx cy' raw v vx vy

include data data' in
theoremₛ core_bridge :
    ∃ L', BooleanZF.Bh_d tar (ι B) (ι S) (ι z) B' S' z' L' ∧
      (∀ a b v, Entry_d N₀ a v L' → Entry_d N₀ b v L' → a = b) ∧
      (∀ a, M.mem a B → ∀ x', Entry_d N₀ (ι a) x' L' ↔ lifted a x') ∧
      ∀ a x r s, Entry_d N₀ a x L' → Entry_d N₀ a r (ι g) → Entry_d N₀ x s g' → ValueEq_d N₀ r s := by
  obtain_dep ⟨L,ff,read⟩ := core_map Z Z' ι inj all hw py nat py' random reg rand' reg' book
  have old := (boolean_iff Z').mp (transfer_finite_boolean Z Z' ι inj all alg)
  have pg := transfer_probability Z Z' ι inj all hw data.1
  have margin : ∀ a x r s, Entry_d N₀ a x L → Entry_d N₀ a r (ι g) →
      Entry_d N₀ x s g' → ValueEq_d N₀ r s := by
    intro a x r s ax ar xs
    obtain_dep ⟨i,j,ij,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all ar
    obtain_dep ⟨X,X',mx,xi,cx,rx⟩ := (read i ((member).mp (ff.input_mem_of_pairMember ax)) _).mp ax
    exact core_price Z Z' ι inj all hw py nat py' random reg alg data rand' reg' alg' data' book mx cx xi rx ij xs
  have hom : BooleanZF.Bh_d tar (ι B) (ι S) (ι z) B' S' z' L := by
    refine charged_boolean_finite Z' nat old alg' pg data'.1 ff ?_ ?_ margin
    · intro a c x y ax cy ac
      obtain_dep ⟨a,ha,rfl⟩ := (all _ _).mp (ff.input_mem_of_pairMember ax)
      obtain_dep ⟨c,hc,rfl⟩ := (all _ _).mp (ff.input_mem_of_pairMember cy)
      exact (reg'.2.2 _ _).mpr ⟨ff.output_mem_of_pairMember ax,ff.output_mem_of_pairMember cy,
        lifted_order Z Z' ι inj all hw py nat py' random rand' book ((read a ha _).mp ax)
          ((read c hc _).mp cy) ((reg.2.2 _ _).mp ((edge _ _ _).mpr ac)).2.2⟩
    intro a c x y ax cy dis
    obtain_dep ⟨a,ha,rfl⟩ := (all _ _).mp (ff.input_mem_of_pairMember ax)
    obtain_dep ⟨c,hc,rfl⟩ := (all _ _).mp (ff.input_mem_of_pairMember cy)
    exact core_images_apart Z Z' ι inj all hw py nat py' random reg alg rand' reg' alg' book ha hc
      ((read a ha _).mp ax) ((read c hc _).mp cy) (reflect_meet Z Z' ι inj all dis)
  exact ⟨L,hom,fun _ _ _ => charged_injective_finite Z' nat old alg' pg data'.1 margin hom,read,margin⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
