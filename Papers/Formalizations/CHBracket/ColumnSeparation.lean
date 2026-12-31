import Formalizations.CHBracket.ColumnOverlap
import Formalizations.CHBracket.QuotientPair
import Formalizations.CHBracket.ReflectImage

/-!
# Incompatible columns are separated on a ground measure-one set

Decide the absence of a common witness at the root. The set of
conflicts computed in the source model would contain the critical
point after taking the ultrapower if it belonged to the measure.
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

namespace Lifted
variable (T : Lifted S κ w) {i j p q r a b c : S.Domain}
open Cuts.Reflection Palette
variable {g s : S.Domain} {X : T.M₀.X.Domain} {G : S.Domain → Prop}

theorem separate_pair (m : S.mem r κ) (n : S.mem s κ) (k : T.ground.Has g)
    (h : ¬ Overlap_d (S := S) T.first.B T.first.R (T.A.j X).val g κ r s) :
    ∃ W, S.mem W T.W.D ∧ ∀ i, S.mem i W →
      ¬ Overlap_d (S := S) T.ground.B T.ground.R X.val g i r s := by
  let u : T.M₀.X.Domain := ⟨_,T.W.small m⟩
  let v : T.M₀.X.Domain := ⟨_,T.W.small n⟩
  let a : T.M₀.X.Domain := ⟨_,T.W.small (T.ground.small k)⟩
  obtain ⟨Y,y,f⟩ := T.M₀.conflict_set T.W.K T.B T.R X a u v
  rcases T.W.decides Y.property y with l|⟨W,w,e⟩
  · have b := (T.j₁.conflicts T.W.K T.B T.R X a u v Y).mp f
    have ma : (T.j₁.map a).val = g := T.A.fixes (T.ground.small k)
    have mu : (T.j₁.map u).val = r := T.A.fixes m
    have mv : (T.j₁.map v).val = s := T.A.fixes n
    rw [ma,mu,mv] at b
    exact (h ((b κ T.move).mp (T.seed_large l))).elim
  refine ⟨W,w,fun i j z => ?_⟩
  obtain ⟨i',a'⟩ := (e _).mp j
  exact a' ((f _ i').mpr z)

namespace Tables.Roots
variable {T} {C : T.Tables} (P : C.Roots)
    (gen : Generic_d S T.ground.B T.ground.R T.ground.B G)
include gen

theorem separate_using (D : S.Domain → Prop)
    (keep : ∀ g, T.ground.Has g →
      T.W.single.Big (fun i => ¬ Overlap_d (S := S) T.ground.B T.ground.R X.val g i r s) →
      ∃ W, D W ∧ ∀ i, S.mem i W →
        ¬ Overlap_d (S := S) T.ground.B T.ground.R X.val g i r s)
    (m : S.mem r κ) (n : S.mem s κ)
    (disjoint : ∀ p, P.Tail G p → Cuts.Reflection.Hit_d (S := S) T.first.B T.first.R (T.A.j X).val κ r p →
      ¬ Cuts.Reflection.Hit_d (S := S) T.first.B T.first.R (T.A.j X).val κ s p) :
    ∃ W, D W ∧ ∀ i, S.mem i W →
      (∃ p, G p ∧ Cell_d (S := S) X.val i r r p) →
      ¬ ∃ q, G q ∧ Cell_d (S := S) X.val i s s q := by
  have Z := T.W.zf
  let B := T.first.B
  let R := T.first.R
  let D := (T.A.j X).val
  obtainₛ V, f := ⟪p ∈ B | Cuts.Reflection.hit_sat_l(B,R,D,κ,r,p) ∧ Cuts.Reflection.hit_sat_l(B,R,D,κ,s,p)⟫
  obtain ⟨g,k,h⟩ := P.one.uniform T.W.zfc gen (X := V) (by
    intro p a t
    obtain ⟨_,u,v⟩ := (f _).mp a
    exact disjoint _ t u v)
  have mg := (gen.proper _ k).1
  obtain ⟨W,w,e⟩ := keep g mg (T.separate_pair (X := X) m n mg (by
    rintro ⟨p,l,b,c⟩
    obtain ⟨a,u⟩ := P.one.total l
    obtain ⟨_,t⟩ := (P.single _ _).mp u
    exact h _ ((f _).mpr ⟨l,c⟩) ⟨a,u,(T.lower_order ((T.lower _).mpr t.1) mg).mpr
      (t.2.2 _ (T.on_ground mg) ((T.lower _).mp mg) b)⟩))
  refine ⟨W,w,?_⟩
  rintro i z ⟨p,a,b⟩ ⟨q,v,t⟩
  obtain ⟨x,y,l,u⟩ := gen.directed _ _ a v
  obtain ⟨o,j,d,c⟩ := gen.directed _ _ y k
  have trans {r} (m : T.ground.Has r) :=
    T.ground.trans (gen.proper _ j).1 (gen.proper _ y).1 m
  exact e _ z ⟨o,(gen.proper _ j).1,c,⟨p,(gen.proper _ a).1,
    trans (gen.proper _ a).1 d l,b⟩,q,(gen.proper _ v).1,trans (gen.proper _ v).1 d u,t⟩

theorem separate (m : S.mem r κ) (n : S.mem s κ)
    (disjoint : ∀ p, P.Tail G p → Cuts.Reflection.Hit_d (S := S) T.first.B T.first.R (T.A.j X).val κ r p →
      ¬ Cuts.Reflection.Hit_d (S := S) T.first.B T.first.R (T.A.j X).val κ s p) :
    ∃ W, S.mem W T.W.D ∧ ∀ i, S.mem i W →
      (∃ p, G p ∧ Cell_d (S := S) X.val i r r p) →
      ¬ ∃ q, G q ∧ Cell_d (S := S) X.val i s s q :=
  P.separate_using gen (fun W => S.mem W T.W.D) (fun _ _ h => h) m n disjoint

end Tables.Roots
end Lifted
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
