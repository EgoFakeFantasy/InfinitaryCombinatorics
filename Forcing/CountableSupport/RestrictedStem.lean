import SmallOffer
import LocalizationChain
import NaturalGeneric
import EDForcing

/-! Both small stem factors use the original stem forcing. Restricting the range of promises controls their cardinality independently of the continuum. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Restricted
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
open CantorMass Stem Localization
variable {φ χ₀ : BinarySchema 1}
variable (M : Structure.{u}) in
/-- Restrict the promises to R. Stems and the order comparison are unchanged. -/
set_predicate Slice_d / slice_m (R D T B V) in M :=
  ⟪(∀ p, p ∈ B ↔ p ∈ D ∧ ∃ s F, kpair_sat_l(p,s,F) ∧ F ⊆ R) ∧
    ∀ p q, entry_sat_l(p,q,V) ↔ p ∈ B ∧ q ∈ B ∧ entry_sat_l(p,q,T)⟫

include Z in
theoremₛ slice (R D T : M.Domain) : ∃ B V, Slice_d M R D T B V := by
  obtainₛ B,mem := ⟪p ∈ D | ∃ s F, kpair_sat_l(p,s,F) ∧ F ⊆ R⟫
  obtainₛ V,_graph,edge := ⟪p,q ∈ B | entry_sat_l(p,q,T)⟫ using pairs
  exact ⟨B,V,mem,edge⟩

theoremₛ valid (hw : M.IsOmega w) (base : Stem.Base.{u} φ)
    (pos : Stem.Order_d φ χ₀ pairs w D T t) (cut' : Slice_d M R D T B V) :
    Preord_d M B V ∧ Top_d (M := M) B V t := by
  let η : Env M 3 := (((Definable.nilEnv t).push T).push D).push t
  have ok : Preord_d M D T ∧ Top_d (M := M) D T t :=
    (Stem.ordered φ χ₀ base).valid M Z η ((Stem.formula_iff Z φ χ₀ η).mpr ⟨w,hw,pos⟩)
  obtain_dep ⟨_,_,_,_,_,e,empty,tag⟩ := pos
  have tb := (cut'.1 t).mpr ⟨ok.2.1,e,e,tag,fun x hx => (empty x hx).elim⟩
  have bd : M.MemberSubset B D := fun p hp => ((cut'.1 p).mp hp).1
  refine ⟨⟨fun p hp => (cut'.2 p p).mpr ⟨hp,hp,ok.1.1 p (bd p hp)⟩,?_⟩,tb,
    fun p hp => (cut'.2 p t).mpr ⟨hp,tb,ok.2.2 p (bd p hp)⟩⟩
  intro p q r hp hq hr pq qr
  exact (cut'.2 p r).mpr ⟨hp,hr,ok.1.2 p q r (bd p hp) (bd q hq) (bd r hr)
    ((cut'.2 p q).mp pq).2.2 ((cut'.2 q r).mp qr).2.2⟩

theoremₛ size (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ)
    (sz : card R μ) (pos : Stem.Order_d φ χ₀ pairs w D T t)
    (cut' : Slice_d M R D T B V)
    (labels : card X w)
    (info : ∀ s F, Admits (M := M) φ w s F → M.mem s X ∧ fin w F) :
    card B μ := by
  obtain_dep ⟨F,read,sf⟩ := ZF.finite_family_space_l pairs zf hw inf sz
  obtainₛ Y,box := ⟪X × F⟫ using pairs
  apply subset_size Z _ (ZF.infinite_product_l pairs zf hw inf (compose_size Z labels inf.2) sf box)
  intro p hp
  obtain_dep ⟨hd,s,G,ps,gr⟩ := (cut'.1 p).mp hp
  obtain_dep ⟨_,_,mem,_⟩ := pos
  obtain_dep ⟨_,u,H,pu,h⟩ := (mem p).mp hd
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps pu
  obtain ⟨hs,fg⟩ := info s G h
  exact (box p).mpr ⟨s,hs,G,(read G).mpr ⟨gr,fg⟩,ps⟩

end Guardrail.Restricted
end InfinitaryCombinatorics.CountableSupport
