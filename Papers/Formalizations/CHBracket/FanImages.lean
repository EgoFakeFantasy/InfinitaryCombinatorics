import Formalizations.CHBracket.FanCatalogue
import SlalomSacks

/-!
# Old levels and the downward transfer of a finite lower bound
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
open InfinitaryCombinatorics.CountableSupport.BinaryTree
namespace Fan
variable {w U T L E F G D H K I₀ p q r s t u v x y z n m l k i j a b : S.Domain}
local_alias "perf" => Perfect_d pairs w B T p
variable {c d h f g M N₀ V : S.Domain}
variable {N : Structure.{1}}

structure Guest (S N : Structure.{1}) (w : S.Domain) where
  source : S.Models ZFC
  target : N.Models ZFC
  e : S.Domain → N.Domain
  inj : Function.Injective e
  all : ∀ a y, N.mem y (e a) ↔ ∃ x, S.mem x a ∧ e x = y
  hw : S.IsOmega w
  nat : N.IsOmega (e w)
  bound : ∀ X, S.IsFunctionSpace (pairing source) X w w →
    Bounding.Cofinal_d (pairing target) (e w) (e X)
  trace : ∀ Y, Narrow.Stock_d (pairing source) w Y →
    Narrow.Traces_d (pairing target) (e w) (e Y)


namespace Guest
variable (δ : Guest S N w)
local notation "I" => pairing δ.source
local notation "J" => pairing δ.target
variable {p' s' E' : N.Domain}

theorem mem : N.mem (δ.e x) (δ.e y) ↔ S.mem x y :=
  image_member_l δ.e δ.inj δ.all

theorem entry : Rd_entry_d x y F ↔ Rd_entry_d (δ.e x) (δ.e y) (δ.e F) :=
  image_entry_iff_l δ.e δ.inj δ.all (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l δ.source)))
    δ.target.1 x y F

theorem sub : N.MemberSubset (δ.e x) (δ.e y) ↔ S.MemberSubset x y := by
  constructor
  · exact fun h _ l => δ.mem.mp (h _ (δ.mem.mpr l))
  intro h a m
  obtain ⟨b,k,rfl⟩ := (δ.all _ _).mp m
  exact δ.mem.mpr (h _ k)

theorem digits (d : Two_d S B) : Two_d N (δ.e B) := by
  obtain ⟨a,b,g,h,k⟩ := d
  have v := @image_successor_l S N δ.e δ.inj δ.all δ.target.1 δ.source.1
  refine ⟨δ.e a,δ.e b,?_,v h,v k⟩
  intro u h
  obtain ⟨x,l,_⟩ := (δ.all _ _).mp h
  exact g x l

theorem space (l : Fseq_space_d I w B T) :
    Fseq_space_d J (δ.e w) (δ.e B) (δ.e T) :=
  image_fseq_l (ZFC.models_zf_l δ.source) (ZFC.models_zf_l δ.target)
    δ.e δ.inj δ.all δ.hw δ.nat l

theorem length (r : Fseq_space_d I w B T) (hs : S.mem s T) :
    N.IsSequenceOfLength J (δ.e s) (δ.e n) ↔ S.IsSequenceOfLength I s n := by
  obtain ⟨m,l,g⟩ := (r _).mp hs
  have b := BinaryTree.length δ.source δ.hw l g
  have d := BinaryTree.length δ.target δ.nat (δ.mem.mpr l)
    (show N.IsSetFunctionFromTo J (δ.e s) (δ.e m) (δ.e B) from
      image_function_l δ.e δ.inj δ.all g)
  constructor
  · intro u
    exact δ.inj (d.length_eq δ.target.1 u) ▸ b
  intro u
  exact b.length_eq δ.source.1 u ▸ d

theorem layer_image (r : Fseq_space_d I w B T) (l : Layer_d I T n A) :
    Layer_d J (δ.e T) (δ.e n) (δ.e A) := by
  intro x
  constructor
  · intro h
    obtain ⟨s,k,rfl⟩ := (δ.all _ _).mp h
    obtain ⟨m,v⟩ := (l _).mp k
    exact ⟨δ.mem.mpr m,(δ.length r m).mpr v⟩
  rintro ⟨h,v⟩
  obtain ⟨s,m,rfl⟩ := (δ.all _ _).mp h
  exact δ.mem.mpr ((l s).mpr ⟨m,(δ.length r m).mp v⟩)

theorem jobs_image (r : Jobs_d I A k B D) :
    Jobs_d J (δ.e A) (δ.e k) (δ.e B) (δ.e D) := by
  obtain ⟨X,Y,l,m,t⟩ := r
  exact ⟨δ.e X,δ.e Y,image_product_l δ.e δ.inj δ.all l,image_product_l δ.e δ.inj δ.all m,
    image_product_l δ.e δ.inj δ.all t⟩

theorem heavy_pull (v : Heavy_d J (δ.e E) (δ.e s) (δ.e D)) : Heavy_d I E s D := by
  rintro H h ⟨f,a⟩
  apply v (δ.e H) _ ⟨δ.e f,image_injection_l δ.e δ.inj δ.all a⟩
  intro t
  constructor
  · intro m
    obtain ⟨u,k,rfl⟩ := (δ.all _ _).mp m
    obtain ⟨l,e⟩ := (h _).mp k
    exact ⟨δ.mem.mpr l,δ.sub.mpr e⟩
  rintro ⟨m,r⟩
  obtain ⟨x,l,rfl⟩ := (δ.all _ _).mp m
  exact δ.mem.mpr ((h _).mpr ⟨l,δ.sub.mp r⟩)

theorem both_image (h : Both_d (S := S) E s C) :
    Both_d (S := N) (δ.e E) (δ.e s) (δ.e C) := by
  obtain ⟨⟨x,l,y,r,d,f,g,i,m⟩,u,a,v,b,k,p,q,n,o⟩ := h
  exact ⟨⟨δ.e x,δ.mem.mpr l,δ.e y,δ.mem.mpr r,δ.sub.mpr d,δ.sub.mpr f,
    fun e => g (δ.inj e),δ.mem.mpr i,δ.mem.mpr m⟩,
    δ.e u,δ.mem.mpr a,δ.e v,δ.mem.mpr b,δ.sub.mpr k,δ.sub.mpr p,fun e => q (δ.inj e),
    fun h => n (δ.mem.mp h),fun h => o (δ.mem.mp h)⟩

theorem level_code (r : Catalogue I w B T K c L) (v : Perfect_d J (δ.e w) (δ.e B) (δ.e T) p')
    (m : N.mem s' (δ.e w)) (l : Layer_d J p' s' E') : N.mem E' (δ.e K) := by
  have sub t (h : N.mem t E') := (l t).mp h
  have fin : Finite_d J (δ.e w) E' := finite_level δ.target δ.nat v.2.1 v.1 m
    (fun t h => ⟨v.2.2.1.1 t (sub t h).1,(sub t h).2⟩)
  obtain ⟨X,i,j,rfl⟩ := Mad.Blocks.finite_pull δ.source δ.target δ.e δ.inj δ.all
    δ.hw δ.nat (A := T) (fun t h => v.2.2.1.1 t (sub t h).1) fin
  exact δ.mem.mpr ((r.codes _).mpr ⟨i,j⟩)

end Guest
end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
