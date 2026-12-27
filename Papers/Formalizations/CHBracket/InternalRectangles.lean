import Formalizations.CHBracket.RankedReadings

/-!
# Internal relations from ordinal indices

An index relation may give an element more than one code. A code can
only refer to one element. This is enough to pull a relation back,
apply the rank estimate and decode it inside the first ultrapower.

Haoxuan Ye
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

namespace Cuts
variable {w κ : S.Domain}
namespace TransitiveModel
variable (M : TransitiveModel S)
variable {V X Y F G A B C D E W P R T U H N K L J b i j k x y z a α β γ p q r s t u v : S.Domain}


/-- An index relation in the model, with unique values on the indicated domain. -/
structure Indexed (α X F : S.Domain) : Prop where
  set : S.mem X M.U
  codes : S.mem F M.U
  unique : ∀ i, S.mem i α → ∀ x y, Rd_entry_d i x F → Rd_entry_d i y F → x = y
  total : ∀ x, S.mem x X → ∃ i, S.mem i α ∧ Rd_entry_d i x F

theorem rectangle_iff {A B H : M.X.Domain}
    (prod : ∀ p, M.X.mem p H ↔ ∃ x, M.X.mem x A ∧ ∃ y, M.X.mem y B ∧ KPair_d M.X p x y)
    (p : S.Domain) :
    S.mem p H.val ↔ ∃ x, S.mem x A.val ∧ ∃ y, S.mem y B.val ∧ KPair_d S p x y := by
  constructor
  · intro m
    obtain ⟨x,i,y,j,t⟩ := (prod ⟨_,M.down H.property m⟩).mp m
    exact ⟨_,i,_,j,image_kpair_l M.val M.full t⟩
  rintro ⟨x,i,y,j,t⟩
  let u : M.X.Domain := ⟨x,M.down A.property i⟩
  let v : M.X.Domain := ⟨y,M.down B.property j⟩
  obtain ⟨r,h⟩ := (kp_pair_l (ZFCMinus.models_kp_l M.theory)).total u v
  have eq : p = r.val := kpair_unique_l S M.z.1 t (image_kpair_l M.val M.full h)
  exact eq.symm ▸ (prod r).mpr ⟨u,i,v,j,h⟩

theorem rectangle (x : S.mem X M.U) (y : S.mem Y M.U) :
    ∃ P, S.mem P M.U ∧ S.IsCartesianProduct (pairing M.z) P X Y := by
  obtain ⟨P,p⟩ := KP.kprod_exists_l (ZFCMinus.models_kp_l M.theory)
    (⟨X,x⟩ : M.X.Domain) ⟨Y,y⟩
  exact ⟨_,P.property,M.rectangle_iff p⟩

theorem Indexed.decode {M : TransitiveModel S}
    (idx : M.Indexed α X F) (m : S.mem α M.U) (b : S.mem B M.U)
    (g : S.mem G M.U)
    (e : ∀ p, S.mem p E → ∃ x, S.mem x X ∧ ∃ y, S.mem y B ∧ KPair_d S p x y)
    (code : ∀ i, S.mem i α → ∀ x, S.mem x X → Rd_entry_d i x F → ∀ y, S.mem y B →
      (Rd_entry_d i y G ↔ Rd_entry_d x y E)) :
    S.mem E M.U := by
  let a : M.X.Domain := ⟨_,m⟩
  let u : M.X.Domain := ⟨_,idx.set⟩
  let v : M.X.Domain := ⟨_,b⟩
  let f : M.X.Domain := ⟨_,idx.codes⟩
  let r : M.X.Domain := ⟨_,g⟩
  have ext := M.ext
  have sep : Sep_schema_d M.X := M.separation
  obtain ⟨P,p⟩ := KP.kprod_exists_l (ZFCMinus.models_kp_l M.theory) u v
  obtainₛ T,t := ⟪z ∈ P | ∃ x y, kpair0_sat_l(z,x,y) ∧
    ∃ i ∈ a, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,y,r)⟫ via sep
  have table := cut_table (ZFCMinus.models_kp_l M.theory) p t
  suffices E = T.val from this.symm ▸ T.property
  apply M.z.1.eq_of_same_members
  intro q
  constructor
  · intro l
    obtain ⟨x,h,y,k,w⟩ := e _ l
    let x' : M.X.Domain := ⟨x,M.down idx.set h⟩
    let y' : M.X.Domain := ⟨y,M.down b k⟩
    obtain ⟨i,j,n⟩ := idx.total _ h
    let i' : M.X.Domain := ⟨i,M.down m j⟩
    have z := (code i j x h n y k).mpr ⟨_,w,l⟩
    obtain ⟨d,c,l'⟩ := (M.entry x' y' T).mp ((table.2 x' y').mpr
      ⟨h,k,i',j,(M.entry i' x' f).mpr n,(M.entry i' y' r).mpr z⟩)
    exact kpair_unique_l S M.z.1 c w ▸ l'
  intro l
  obtain ⟨x,h,y,k,w⟩ := table.1 ⟨q,M.down T.property l⟩ l
  obtain ⟨_,_,i,j,n,o⟩ := (table.2 x y).mp ⟨_,w,l⟩
  obtain ⟨d,c,l'⟩ := (code i.val j x.val h ((M.entry i x f).mp n) y.val k).mp
    ((M.entry i y r).mp o)
  have eq : d = q := kpair_unique_l S M.z.1 c (image_kpair_l M.val M.full w)
  exact eq ▸ l'

end TransitiveModel
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
