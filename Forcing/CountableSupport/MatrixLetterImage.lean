import MatrixLetters
import YesMetaZFC.Model.Forcing.Boolean.QuotientProjection
import MatrixSuborder

/-! The reading is absolute and hits any old function arbitrarily late. -/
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
local_alias "fin" => Finite_d pairs
local_alias "prod" => M.IsCartesianProduct pairs
variable {M' : Structure.{u}} (z' : M'.Models ZFC)
    (j' : M.Domain → M'.Domain) (inj' : Function.Injective j')
    (full' : ∀ a y, M'.mem y (j' a) ↔ ∃ x, M.mem x a ∧ j' x = y)
include Z z' inj' full'

theoremₛ image_letter :
    Letter_d M' (j' A) (j' p) (j' n) (j' m) ↔ Letter_d M A p n m := by
  obtain_dep ⟨u,tag⟩ := pairs.total n m
  have key := image_kpair_l j' full' tag
  have edge := image_entry_iff_l j' inj' full' (KP.exists_pair kp) z'.1 p u A
  constructor
  · rintro ⟨v,pair,ev⟩
    obtain rfl := kpair_unique_l M' z'.1 key pair
    exact ⟨u,tag,edge.mpr ev⟩
  rintro ⟨v,pair,ev⟩
  obtain rfl := kpair_unique_l M Z.1 tag pair
  exact ⟨j' u,key,edge.mp ev⟩

/-- Only the checked order and the checked table of readings
are needed. All newly added functions will be tested against them. -/
theoremₛ image_free (h : Free_d M w P Q A) : Free_d M' (j' w) (j' P) (j' Q) (j' A) := by
  constructor
  · intro a ha c hc d hd x hx y hy compatible read₁ read₂
    obtain ⟨p,hp,rfl⟩ := (full' P a).mp ha
    obtain ⟨q,hq,rfl⟩ := (full' P c).mp hc
    obtain ⟨n,hn,rfl⟩ := (full' w d).mp hd
    obtain ⟨m,hm,rfl⟩ := (full' w x).mp hx
    obtain ⟨k,hk,rfl⟩ := (full' w y).mp hy
    exact congrArg j' (h.1 p hp q hq n hn m hm k hk
      ((image_cmp_l zf z'.1 j' inj' full').mp compatible)
      ((image_letter Z z' j' inj' full').mp read₁) ((image_letter Z z' j' inj' full').mp read₂))
  intro a ha x hx
  obtain ⟨p,hp,rfl⟩ := (full' P a).mp ha
  obtain ⟨k,hk,rfl⟩ := (full' w x).mp hx
  obtain_dep ⟨n,hn,kn,possible⟩ := h.2 p hp k hk
  have mem {x y} : M'.mem (j' x) (j' y) ↔ M.mem x y := image_member_l j' inj' full'
  refine ⟨j' n,mem.mpr hn,mem.mpr kn,?_⟩
  intro y hy
  obtain ⟨m,hm,rfl⟩ := (full' w y).mp hy
  obtain_dep ⟨q,hq,qp,word⟩ := possible m hm
  exact ⟨j' q,mem.mpr hq,(image_entry_iff_l j' inj' full' (KP.exists_pair kp) z'.1 q p Q).mp qp,
    (image_letter Z z' j' inj' full').mpr word⟩

omit Z z' inj' full' in
theoremₛ letter_unique (h : Free_d M w P Q A) (gen : Generic_d M P Q P Ω)
    (hn : M.mem n w) (hm : M.mem m w) (hk : M.mem k w)
    (gp : Ω p) (gq : Ω q) (a : Letter_d M A p n m) (b : Letter_d M A q n k) : m = k := by
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
  exact h.1 p (gen.proper _ gp).1 q (gen.proper _ gq).1 n hn m hm k hk
    ⟨r,⟨(gen.proper _ gr).1,(gen.proper _ gr).2,rp⟩,rq⟩ a b

omit z' inj' full' in
theoremₛ match_digit (h : Free_d M w P Q A) (gen : Generic_d M P Q P Ω)
    (total : ∀ n, M.mem n w → ∃ m, M.mem m w ∧ ent n m f) (hk : M.mem k w) :
    ∃ n m p, M.mem n w ∧ M.mem k n ∧ M.mem m w ∧ ent n m f ∧ Ω p ∧ Letter_d M A p n m := by
  obtainₛ D,law := ⟪p ∈ P | ∃ n ∈ w, k ∈ n ∧ ∃ m ∈ w, entry_sat_l(n,m,f) ∧ Letter_d(A,p,n,m)⟫
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  obtain_dep ⟨q,gq,qd⟩ := gen.meets p gp D (by
    intro r rp
    obtain_dep ⟨n,hn,kn,read⟩ := h.2 r rp.1 k hk
    obtain_dep ⟨m,hm,nm⟩ := total _ hn
    obtain_dep ⟨q,hq,qr,word⟩ := read m hm
    exact ⟨q,⟨hq,nz Z hq,qr⟩,(law _).mpr ⟨hq,n,hn,kn,m,hm,nm,word⟩⟩)
  obtain_dep ⟨_,n,hn,kn,m,hm,nm,word⟩ := (law _).mp qd
  exact ⟨n,m,q,hn,kn,hm,nm,gq,word⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
