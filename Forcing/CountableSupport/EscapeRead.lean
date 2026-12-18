import EscapeObstacle

/-! Evaluate the existing coordinate name in the terminal extension. Only compatibility at the chosen slot is required. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Escape
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
structure Axis (I₀ : kpair_convention_l.Interpretation M)
    (i b t P K D V : M.Domain) : Prop where
  step : ∃ j B R C J W, Extension I₀ i j b t P B R C J W ∧
    Row_link_d I₀ j C J D V ∧ Check_d M b K W

theoremₛ compatible (axis : Axis pairs i b t P K D V)
    (hp : M.mem p P) (hq : M.mem q P)
    (px : Matrix.Slot_d M i b t b p x) (qy : Matrix.Slot_d M i b t b q y)
    (joint : cmp D V D x y) : cmp P K P p q := by
  obtain_dep ⟨_,_,_,_,_,_,ext,link,cw⟩ := axis.step
  obtain_dep ⟨_,ca,named,next⟩ := ext.factor
  obtain_dep ⟨f,law,reg⟩ := slot_embed Z ext.row ca cw next ext.ran.order named
  have hx := slot_mem Z ext.row ca next ext.row.base hp px
  have hy := slot_mem Z ext.row ca next ext.row.base hq qy
  exact (reg.compat p q x y ((law p x).mpr ⟨hp,px⟩) ((law q y).mpr ⟨hq,qy⟩)).mp
    (((of_link Z link).2.2.1 x hx y hy).mp joint)

variable (row : Row_stage_d M α D V b)
    (gen : Generic_d M D V D Ω) (ez : (large).Models ZFC)
    (e₀ : M.Domain → (large).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D Ω t (e₀ a))
    (full : ∀ a y, y ∈ e₀ a ↔ ∃ z, M.mem z a ∧ e₀ z = y)
    (inj : Function.Injective e₀)
include row gen ez chk full inj

theoremₛ decided (axis : Axis pairs i b t P K D V) (book : Matrix.Free_d M w P K L)
    (nf : CoordinateName_d M α P b t D f)
    {H' g' : (large).Domain} (vf : Qval_d M D V D Ω f H')
    (read : Tune_d (pairing ez) (e₀ w) (e₀ L) H' (e₀ i) g')
    (hi : M.mem i α) (gp : Ω p) (hn : M.mem n w) (hm : M.mem m w)
    (digit : Says_d M b t P L D V i n m p) :
    Entry_d (large) (e₀ n) (e₀ m) g' := by
  obtain_dep ⟨z,hz,word',x,hx,sx,px⟩ := digit
  have gx := gen.upward p x gp hx px
  have val := coordinate_value Z row gen e₀ chk full nf vf
  have iz := (val (e₀ i) (e₀ z)).mpr ⟨i,hi,rfl,z,⟨hz,x,sx,gx⟩,rfl⟩
  have mem {u v} : (large).mem (e₀ u) (e₀ v) ↔ M.mem u v := image_member_l e₀ inj full
  obtain_dep ⟨y,hy,ny⟩ := read.1.2.2 (e₀ n) (mem.mpr hn)
  obtain ⟨k,hk,rfl⟩ := (full w y).mp hy
  obtain_dep ⟨a,ia,h⟩ := (read.2 _ _ ny).2 ⟨e₀ m,mem.mpr hm,e₀ z,iz,
    (image_letter Z ez e₀ inj full).mpr word'⟩
  obtain_dep ⟨j,_,eq,u,⟨hu,d,sd,gd⟩,rfl⟩ := (val _ _).mp ia
  have ji := inj eq
  subst j
  obtain_dep ⟨r,gr,rx,rd⟩ := gen.directed x d gx gd
  have pair := compatible Z axis hz hu sx sd ⟨r,⟨(gen.proper r gr).1,(gen.proper r gr).2,rx⟩,rd⟩
  have same := book.1 z hz u hu n hn m hm k hk pair word' ((image_letter Z ez e₀ inj full).mp h)
  subst k
  exact ny

theoremₛ witnesses (hw : M.IsOmega w) (sub : M.MemberSubset κ α)
    (axes : ∀ i, M.mem i κ → Axis pairs i b t P K D V)
    (book : Matrix.Free_d M w P K L) :
    ∃ f, BaireRows_d (pairing ez) (e₀ w) (e₀ κ) f ∧ ∀ i, M.mem i κ →
      ∀ g, Entry_d (large) (e₀ i) g f → ∀ p, Ω p → ∀ n, M.mem n w → ∀ m, M.mem m w →
        Says_d M b t P L D V i n m p → Entry_d (large) (e₀ n) (e₀ m) g := by
  obtain_dep ⟨r,nf⟩ := coordinate_name Z row.base α P t
  obtain_dep ⟨X,val⟩ := name_value_l (R := V) (z := D) (U := Ω) nf.1
  obtain_dep ⟨Y,f,fn,read⟩ := readings ez (image_omega_l (hEN := ez.1) e₀ inj full zf
    (internal_foundation_l row.order zf gen) hw
    (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) Y (e₀ w))) (e₀ κ) (e₀ L) X
  refine ⟨f,⟨⟨Y,fn⟩,fun i g ig => (read i g ig).1⟩,?_⟩
  intro i hi g ig p gp n hn m hm
  exact decided Z row gen ez e₀ chk full inj (axes i hi) book nf val (read _ _ ig)
    (sub i hi) gp hn hm

end Guardrail.Escape
end InfinitaryCombinatorics.CountableSupport
