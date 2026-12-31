import RestrictedRandomRead
import PredictionFamily
import RestrictedRandomDense

/-! Read a new Cantor real and reflect each alleged hit to an old point in an avoiding condition. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Random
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
open Prediction
open DiagramCodes InternalRelation
open CantorMass
variable {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC) (e₀ : M.Domain → K₀.Domain)
    (inj : Function.Injective e₀)
    (full : ∀ a y, K₀.mem y (e₀ a) ↔ ∃ t, M.mem t a ∧ e₀ t = y)
    (hw : M.IsOmega w) (ord' : Order_d pairs w E S I V T) {G₀ : K₀.Domain}
    (sub : K₀.MemberSubset G₀ (e₀ I))
    (gen : Generic_d M I V I (fun p => K₀.mem (e₀ p) G₀))
include Z C₀ inj full hw ord' sub gen

/-- The real is formed in the receiving extension. Every prefix
of it occurs on each condition in the generic filter. -/
theoremₛ point : ∃ x, K₀.MemberSubset x (e₀ w) ∧
    ∀ Y, K₀.mem (e₀ Y) G₀ → ∀ n, M.mem n w →
      ∃ y, M.mem y Y ∧ Agree_d K₀ (e₀ n) x (e₀ y) := by
  have mem {a b} : K₀.mem (e₀ a) (e₀ b) ↔ M.mem a b := image_member_l e₀ inj full
  let ω' := e₀ w
  have z := ZFC.models_zf_l C₀
  obtainₛ x,cut := ⟪i ∈ ω' | ∃ X ∈ G₀, ∀ y ∈ X, i ∈ y⟫
  refine ⟨x,fun i hi => ((cut i).mp hi).1,?_⟩
  intro Y gy n hn
  obtain_dep ⟨X,gx,fixed⟩ := meet_prefix Z ord' gen hn
  obtain_dep ⟨y,xy,yy⟩ := join Z ord' hw gen gx gy
  refine ⟨y,yy,fun j hj => ?_⟩
  obtain ⟨i,hi,rfl⟩ := (full n j).mp hj
  constructor
  · intro ix
    obtain_dep ⟨_,U,gu,all⟩ := (cut (e₀ i)).mp ix
    obtain ⟨A,_,rfl⟩ := (full I U).mp (sub U gu)
    obtain_dep ⟨t,tx,ta⟩ := join Z ord' hw gen gx gu
    exact mem.mpr ((fixed t tx y xy i hi).mp (mem.mp (all _ (mem.mpr ta))))
  intro iy
  refine (cut (e₀ i)).mpr ⟨mem.mpr ((hw.isOrdinal kp).transitive n hn i hi),e₀ X,gx,?_⟩
  intro v hv
  obtain ⟨t,tx,rfl⟩ := (full X v).mp hv
  exact mem.mpr ((fixed y xy t tx i hi).mp (mem.mp iy))

omit sub in
theoremₛ escapes {x : K₀.Domain}
    (read : ∀ Y, K₀.mem (e₀ Y) G₀ → ∀ n, M.mem n w →
      ∃ y, M.mem y Y ∧ Agree_d K₀ (e₀ n) x (e₀ y))
    (alpha : RandomCode.Alphabet_d pairs w E) (hf : M.mem f S) (J : K₀.Domain) :
    ¬ RandomCode.Recurs_d (pairing C₀) (e₀ w) (e₀ E) J (e₀ f) x := by
  have mem {a b} : K₀.mem (e₀ a) (e₀ b) ↔ M.mem a b := image_member_l e₀ inj full
  have nat := image_omega_kp_l e₀ inj full zf (ZF.modelsKP (ZFC.models_zf_l C₀)) hw
  obtain_dep ⟨Y,gy,k,hk,no⟩ := meet_code Z ord' gen hf
  intro hit
  obtain_dep ⟨i,hi,ik,_,v,iv,n,A,⟨s,sv,sa,cost⟩,a,ha,eq⟩ :=
    hit (e₀ k) (mem.mpr hk) (e₀ k) (mem.mpr hk)
  obtain ⟨j,hj,rfl⟩ := (full w i).mp hi
  obtain_dep ⟨b,u,bu,eq',rfl⟩ := image_entry_pull_l kp C₀.1 e₀ inj full iv
  have bj := inj eq'
  subst b
  obtain_dep ⟨t,d,td,rfl,_⟩ := image_entry_pull_l kp C₀.1 e₀ inj full sv
  obtain_dep ⟨K,keys,fn⟩ := alpha
  obtain_dep ⟨m,hm,B,tag,_⟩ := (keys t).mp (fn.1.input_mem_of_pairMember td)
  obtain ⟨rfl,rfl⟩ := (pairing C₀).injective (image_kpair_l e₀ full tag) sa
  obtain_dep ⟨y,hy,agree⟩ := read Y gy m hm
  exact no y hy j hj (fun h => ik (mem.mpr h)) u bu
    ((RandomCode.lit_iff Z C₀ e₀ inj full hw nat ⟨K,keys,fn⟩ hj).mp
      ⟨e₀ m,e₀ B,⟨e₀ t,sv,sa,cost⟩,a,ha,CantorMass.link eq agree⟩)

end Guardrail.Random
end InfinitaryCombinatorics.CountableSupport
