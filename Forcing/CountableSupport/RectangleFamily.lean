import RectangleNames

/-! Simultaneous genericity over the rows omitting a coordinate. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
/-- Data at a column of a full matrix of a checked poset. -/
structure Box (I : kpair_convention_l.Interpretation M)
    (w b δ γ W X L F G D V P Q A T t : M.Domain) : Prop where
  omega : M.IsOmega w
  power : M.IsPowerSetOf X W
  matrix : Grid_d I w b δ X L
  exec : Executed_d I w b δ L
  top : Cell_d M L W F G
  hd : ent γ D F
  hv : ent γ V G
  op : order P Q P
  ca : Check_d M b P A
  ct : Check_d M b Q T
  schedule : Constant_d M W γ A T t

variable (box : Box pairs w b δ γ W X L F' G' D V P Q A T t)
include box

theoremₛ Box.row : Row_stage_d M γ D V b :=
  ((box.matrix.2.2.1 _ _ _).mp box.top).2.1.stages γ D V box.hd box.hv

theoremₛ Box.ccc : Ccc_d M pairs w D V D :=
  (box.exec W F' G' box.top).2.2 γ D V box.hd box.hv

variable (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D Ω t (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include gen chk full inj

/-- Use the same terminal object H and the same check map over
every intermediate extension. The coordinates outside that row
are generic there, including for its newly added dense sets. -/
theoremₛ coordinate_family (nf : CoordinateName_d M γ P b t D f)
    {H : (large).Domain} (vf : Qval_d M D V D Ω f H)
    (lo : Cell_d M L S F G) (hb : ent γ B F) (hr : ent γ R G)
    {ι : (small).Domain → (large).Domain} (inc : PrefixMap Z B R D V Ω ι)
    (ig : M.mem i γ) (miss : ¬Pick_d M S i A T t) :
    ∃ j : M.Domain → (small).Domain, (∀ a, ι (j a) = e a) ∧ Function.Injective j ∧
      (∀ a y, y ∈ j a ↔ ∃ z, M.mem z a ∧ j z = y) ∧
      Generic_d (small) (j P) (j Q) (j P)
        (fun y => Entry_d (large) (e i) (ι y) H) := by
  have mat := box.matrix
  have sw := (box.power S).mp ((mat.2.2.1 _ _ _).mp lo).1
  have smallRow := ((mat.2.2.1 _ _ _).mp lo).2.1.stages γ B R hb hr
  obtain_dep ⟨U,uw,dis,sel⟩ := single_plan Z (box.schedule.2.1 i ig) miss
  obtain_dep ⟨H',K',mid⟩ := (mat.2.1 U ((box.power U).mpr uw)).2
  obtain_dep ⟨p,hp⟩ := inc.generic.inhabited
  have gb := inc.generic.upward p b hp smallRow.base (smallRow.top _ hp.1)
  obtain_dep ⟨j,cj,fj,ij⟩ := check_map_l smallRow.order zf inc.generic gb
  have align a : ι (j a) = e a := by
    obtain_dep ⟨v,cv,_⟩ := zf_check_l M zf smallRow.base a
    exact qval_unique_l (inc.names _ _ (cj a v cv)) (chk a v cv)
  refine ⟨j,align,ij,fj,?_⟩
  have eq : (fun y => Entry_d (large) (e i) (ι y) H) =
      CheckedFilter (N := small) j P (Coordinate M i b t Ω) := by
    funext y
    apply propext
    rw [coordinate_value Z (Box.row Z box) gen e chk full nf vf]
    constructor
    · rintro ⟨k,_,eq,p,hp,py⟩
      obtain rfl := inj eq
      exact ⟨p,hp,inc.injective ((align p).trans py)⟩
    rintro ⟨p,hp,py⟩
    exact ⟨i,ig,rfl,p,hp,(align p).symm.trans (congrArg ι py)⟩
  rw [eq]
  exact slot_generic Z box.omega mat lo box.top sw hb hr box.hd box.hv mid
    (box.exec _ _ _ mid).1 uw dis ig sel box.ca box.ct box.op gen j cj fj ij

end Matrix
end InfinitaryCombinatorics.CountableSupport
