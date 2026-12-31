import Formalizations.CHBracket.StageThreshold
import Formalizations.CHBracket.GradePatch

/-!
# Simultaneous retention of all requested tail grades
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
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
namespace ReadingRows
variable {g₀ : Grades π w}

set_predicate Together_d / stageTogether_m (k w B R L E N α a p q T A) in S :=
  ⟪A ⊆ T → ∃ b ∈ B, stageSubroot_sat_l(k,B,R,L,α,a,b) ∧ ∃ r ∈ B,
    stageOver_sat_l(k,B,R,L,α,q,b,r) ∧ saveGrades_sat_l(k,w,B,R,L,E,N,A,p,r)⟫

namespace Readout
variable (v₀ : Readout g₀ α F d₀)
include v₀

theorem common (da : Subroot π α d₀ a) (hn : S.mem n w) (hj : S.mem j w) (nj : S.mem n j)
    (lp : Label π α F n p a) (lq : Label π α F j q a)
    (t : g₀.Budget T) (back : g₀.BackOf α T) (v : Steady g₀ α F T a n) :
    ∃ b r, Subroot π α a b ∧ Over π α q b r ∧ g₀.Save T p r := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  let ρ := ((((((((((((Definable.nilEnv π.k).push π.k).push w).push π.B).push π.R).push π.L).push g₀.E).push g₀.N).push α).push a).push p).push q).push T
  let φ : UnarySchema 12 := {
    code := closedₛ stageTogether_m (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read X : φ.denote ρ X ↔ Together_d (S := S) π.k w π.B π.R π.L g₀.E g₀.N α a p q T X :=
    readₛ stageTogether_sat_l π.z.1 (ρ.push X) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices h : φ.denote ρ T by
    obtain ⟨b,_,u,r,_,s,y⟩ := (read T).mp h (fun _ x => x)
    exact ⟨b,r,u,s,y⟩
  refine ZF.finite_ind_l (pairing π.z) zf' v₀.hw φ ρ ?_ ?_ T t.2
  · intro O e
    obtain ⟨b,hb,h,r,hr,u,rp⟩ := v₀.descend a da _ _ _ _ hn hj nj lp lq
    refine (read _).mpr fun _ => ⟨b,hb,h,r,hr,u,lp.2.1,hr,rp,?_⟩
    rintro _ _ _ _ ⟨_,_,l⟩
    exact (e _ l).elim
  intro X x Y _ ih add
  apply (read _).mpr
  intro sub
  have into : S.MemberSubset X T := fun _ z => sub _ ((add _).mpr (.inl z))
  obtain ⟨b,hb,ab,r,_,u,s⟩ := (read _).mp ih into
  have xt := sub x ((add _).mpr (.inr rfl))
  obtain ⟨i,ei,m,hm,h,_⟩ := t.1.1 _ xt
  have im : Rd_entry_d i m T := ⟨x,h,xt⟩
  have ia : ¬ S.mem i α := by
    intro z
    apply KP.mem_irrefl_d kp' i
    rcases back _ ei _ hm im with rfl|l
    · exact z
    exact (π.ord.mem (g₀.below ei)).transitive _ l _ z
  obtain ⟨c,hc,bc,y,hy,o,yp,guard⟩ := v _ ei ia _ hm im _ hb ab _ hn
    (KP.mem_irrefl_d kp' _) _ hj nj _ lp.2.1 _ lq.2.1 (label_down π lp ab) (label_down π lq ab)
  have w' : g₀.BackOf α X := by
    rintro _ e _ k ⟨z,f,b⟩
    exact back _ e _ k ⟨z,f,into _ b⟩
  have l := g₀.save_trans s (g₀.rebase_save w' (over_weaker π u o bc.2).1)
  refine ⟨c,hc,sub_trans π da.1 ab bc,y,hy,o,lp.2.1,hy,yp,?_⟩
  rintro i' e m' u' ⟨z,r,k₀⟩
  rcases (add _).mp k₀ with d|rfl
  · exact l.2.2.2 _ e _ u' ⟨_,r,d⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ h r
  exact guard

end Readout
end ReadingRows
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
