import Formalizations.CHBracket.GradeSlice

/-!
# Reading and writing the two tables on an actual successor row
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
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
variable {π : Filtration S} {P : Run S π.k}

namespace Grading
variable {Δ : Grading π P F E M N}

namespace Slice
variable (l₀ : Slice Δ i j)
include l₀

theorem split_out (h : IsSplit (S := S) M i p q r) :
    ∃ p' q' r', Entry_d S p' p F ∧ Entry_d S q' q F ∧ Entry_d S r' r F ∧
      l₀.tr.Duo p' q' r' := by
  obtain ⟨_,_,_,_,j',B,R,D,V,t,a,h⟩ := (Δ.splits _ _ _ _).mp h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := layer_unique (P := P) a l₀.raw
  exact h

theorem split_in (u : Entry_d S p' p F) (v : Entry_d S q' q F) (w : Entry_d S r' r F)
    (h : l₀.tr.Duo p' q' r') : IsSplit (S := S) M i p q r :=
  (Δ.splits _ _ _ _).mpr ⟨l₀.ik,π.small (Δ.code.bounds u).2,π.small (Δ.code.bounds v).2,
    π.small (Δ.code.bounds w).2,j,l₀.B,l₀.R,l₀.X,l₀.Y,l₀.tr.t,l₀.raw,p',q',r',u,v,w,h⟩

theorem guard_out (h : Preserves (S := S) N i m p q) :
    ∃ p' q', Entry_d S p' p F ∧ Entry_d S q' q F ∧ l₀.tr.Guard m p' q' := by
  obtain ⟨_,_,_,_,j',B,R,D,V,t,a,h⟩ := (Δ.grades _ _ _ _).mp h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := layer_unique (P := P) a l₀.raw
  rw [← l₀.base] at h
  exact h

theorem guard_in (mk : S.mem m π.k) (u : Entry_d S p' p F) (v : Entry_d S q' q F)
    (h : l₀.tr.Guard m p' q') : Preserves (S := S) N i m p q := by
  refine (Δ.grades _ _ _ _).mpr ⟨l₀.ik,mk,π.small (Δ.code.bounds u).2,
    π.small (Δ.code.bounds v).2,j,l₀.B,l₀.R,l₀.X,l₀.Y,l₀.tr.t,l₀.raw,p',q',u,v,?_⟩
  rw [← l₀.base]
  exact h

theorem read_guard (hp : S.mem p' l₀.X) (hq : S.mem q' l₀.X)
    (u : Entry_d S p' p F) (v : Entry_d S q' q F)
    (g : Preserves (S := S) N i m p q) : l₀.tr.Guard m p' q' := by
  obtain ⟨a,b,d,e,h⟩ := l₀.guard_out g
  exact l₀.tr.guard_trans (l₀.same hp h.1 u d)
    (l₀.tr.guard_trans h (l₀.same h.2.1 hq e v))

theorem guard_le (g : Preserves (S := S) N i m p q) :
    π.Level j p ∧ π.Level j q ∧ π.Le q p := by
  obtain ⟨a,b,d,e,h⟩ := l₀.guard_out g
  exact ⟨l₀.here h.1 d,l₀.here h.2.1 e,(l₀.read_order h.2.1 h.1 e d).mpr h.2.2.1⟩

theorem guard_refl (mk : S.mem m π.k) (l : π.Level j p) : Preserves (S := S) N i m p p := by
  obtain ⟨a,h,u⟩ := l₀.choose l
  exact l₀.guard_in mk u u (l₀.tr.guard_refl l₀.sacks h)

theorem guard_zero (mk : S.mem m π.k) (emp : ∀ x, ¬ S.mem x m)
    (l : π.Level j p) (k : π.Level j q) (qp : π.Le q p) : Preserves (S := S) N i m p q := by
  obtain ⟨a,h,u⟩ := l₀.choose l
  obtain ⟨b,g,v⟩ := l₀.choose k
  exact l₀.guard_in mk u v (l₀.tr.guard_zero l₀.sacks h g emp ((l₀.read_order g h v u).mp qp))

theorem guard_weaken (mk : S.mem m π.k) (sub : S.MemberSubset m n)
    (g : Preserves (S := S) N i n p q) : Preserves (S := S) N i m p q := by
  obtain ⟨a,b,d,e,h⟩ := l₀.guard_out g
  exact l₀.guard_in mk d e (l₀.tr.guard_weaken sub h)

theorem guard_trans (mk : S.mem m π.k) (g : Preserves (S := S) N i m p q)
    (v : Preserves (S := S) N i m q r) : Preserves (S := S) N i m p r := by
  obtain ⟨a,b,d,e,h⟩ := l₀.guard_out g
  obtain ⟨_,_,_,k,u⟩ := l₀.guard_out v
  exact l₀.guard_in mk d k (l₀.tr.guard_trans h (l₀.read_guard h.2.1 u.2.1 e k v))

end Slice
end Grading
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
