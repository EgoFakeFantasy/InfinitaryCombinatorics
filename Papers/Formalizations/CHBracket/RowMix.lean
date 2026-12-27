import Formalizations.CHBracket.RowFork

/-!
# Mixing two second coordinates in the original name pool

The two names are required to be conditions only over their respective
prefixes. Density below the common prefix supplies the forcing assertion
for the mixed name. Equal names require no mixing, which keeps a missing
coordinate missing on both sides.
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
namespace Blend
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}

set_predicate Pick_d / pickRows_m (p q s t z x) in S :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(x,p) ∧ Formula.satisfies_extensionalEq_iff_eq(z,s)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(x,q) ∧ Formula.satisfies_extensionalEq_iff_eq(z,t))⟫

include Z

theoremₛ mix (o : Cond_order_d S B R B) (h : Name_pool_d S B A v W)
    (k : Supp_d S B W) (g : Fork B R p q u) (hs : S.mem s W) (ht : S.mem t W) :
    ∃ z, S.mem z W ∧ Eq_force_d S B R B p z s ∧ Eq_force_d S B R B q z t ∧
      (s = t → z = s) := by
  by_cases he : s = t
  · subst t
    have n : Name_d S B s := ⟨W,hs,k⟩
    exact ⟨s,hs,eq_force_refl_l o zf g.left n,eq_force_refl_l o zf g.right n,fun _ => rfl⟩
  let ρ := ((((Definable.nilEnv p).push p).push q).push s).push t
  let φ : BinarySchema 4 := {
    code := closedₛ pickRows_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read z x : φ.denote ρ z x ↔ Pick_d (S := S) p q s t z x :=
    readₛ pickRows_sat_l Z.1 ((ρ.push z).push x) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have m := name_pool_mix_l o zf h φ ρ
  have ex : ∃ z, S.mem z W ∧ ∀ x y, S.mem x B → S.mem y W →
      φ.denote ρ y x → Eq_force_d S B R B x z y := by
    apply m
    intro x y a b r _ _ ha _ f j rx ry
    rcases (read _ _).mp f with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases (read _ _).mp j with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact eq_force_refl_l o zf rx.1 ⟨W,ha,k⟩
    · exact (g.apart _ rx.1 rx.2.2 ry.2.2).elim
    · exact (g.apart _ ry.1 ry.2.2 rx.2.2).elim
    · exact eq_force_refl_l o zf rx.1 ⟨W,ha,k⟩
  obtain ⟨z,hz,ok⟩ := ex
  exact ⟨z,hz,ok _ _ g.left hs ((read _ _).mpr (.inl ⟨rfl,rfl⟩)),
    ok _ _ g.right ht ((read _ _).mpr (.inr ⟨rfl,rfl⟩)),fun e => (he e).elim⟩

theoremₛ patch (o : Cond_order_d S B R B) (h : Name_pool_d S B A v W)
    (k : Supp_d S B W) (g : Fork B R p q u) (hs : S.mem s W) (ht : S.mem t W)
    (ha : S.mem A W) (m : Mem_force_d S B R B p s A) (n : Mem_force_d S B R B q t A) :
    ∃ z, S.mem z W ∧ Eq_force_d S B R B p z s ∧ Eq_force_d S B R B q z t ∧
      (s = t → z = s) ∧ Mem_force_d S B R B u z A := by
  obtain ⟨z,hz,l,r,e⟩ := mix Z o h k g hs ht
  have nz : Name_d S B z := ⟨W,hz,k⟩
  have side {p s} (hs : S.mem s W) (m : Mem_force_d S B R B p s A)
      (l : Eq_force_d S B R B p z s) {y} (hy : S.mem y B) (yp : Entry_d S y p R) :
      Mem_force_d S B R B y z A := by
    have ns : Name_d S B s := ⟨W,hs,k⟩
    have i := mem_force_left_l o zf ns nz ⟨W,ha,k⟩ (eq_force_symm_l zf nz ns l) m
    exact ⟨hy,fun x hx => i.2 x ⟨hx.1,hx.2.1,o.trans _ _ _ hx.1 hy i.1 hx.2.2 yp⟩⟩
  refine ⟨z,hz,l,r,e,mem_force_dense_l o g.root ?_⟩
  intro x hx
  obtain ⟨y,hy,yx,d⟩ := g.cover _ hx.1 hx.2.2
  exact ⟨y,⟨hy,fun eq => KP.mem_irrefl_d kp B (eq ▸ hy),yx⟩,
    d.elim (side hs m l hy) (side ht n r hy)⟩

end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
