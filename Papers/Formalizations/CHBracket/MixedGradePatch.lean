import Formalizations.CHBracket.GradePatch
import Formalizations.CHBracket.MixedCombine
import Formalizations.CHBracket.MixedGradeSource
import Formalizations.CHBracket.GradeRectangle

/-!
# Finite protection and changes of prefix in the mixed model

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside

theorem intervals_iff {k w B R L E Y : M.Domain} : Intervals_d (S := M) k w B R L E Y ↔
    Intervals_d (S := A.N) (A.e k) (A.e w) (A.e B) (A.e R) (A.e L) (A.e E) (A.e Y) := by
  let ρ : Env M 7 := ⟨![k,w,B,R,L,E,Y],fun _ => k⟩
  exact (gradeIntervals_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (gradeIntervals_delta ..) ρ).trans
      (gradeIntervals_sat_l A.map.zfc.1 _ _ _ _ _ _ _ _))

theorem level_iff {k B L i p : M.Domain} : Level_d (S := M) k B L i p ↔
    Level_d (S := A.N) (A.e k) (A.e B) (A.e L) (A.e i) (A.e p) := by
  let ρ : Env M 5 := ⟨![k,B,L,i,p],fun _ => k⟩
  exact (level_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (level_delta ..) ρ).trans
      (level_sat_l A.map.zfc.1 _ _ _ _ _ _))

theorem change_iff {k B R L p i : M.Domain} : Change_d (S := M) k B R L p i ↔
    Change_d (S := A.N) (A.e k) (A.e B) (A.e R) (A.e L) (A.e p) (A.e i) := by
  let ρ : Env M 6 := ⟨![k,B,R,L,p,i],fun _ => k⟩
  exact (changeRow_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (changeRow_delta ..) ρ).trans
      (changeRow_sat_l A.map.zfc.1 _ _ _ _ _ _ _))

theorem keep_iff {k B R L Y i n p q : M.Domain} : KeepsAt_d (S := M) k B R L Y i n p q ↔
    KeepsAt_d (S := A.N) (A.e k) (A.e B) (A.e R) (A.e L) (A.e Y) (A.e i) (A.e n) (A.e p) (A.e q) := by
  let ρ : Env M 9 := ⟨![k,B,R,L,Y,i,n,p,q],fun _ => k⟩
  exact (keepsAt_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (keepsAt_delta ..) ρ).trans
      (keepsAt_sat_l A.map.zfc.1 _ _ _ _ _ _ _ _ _ _))

theorem fork_iff {k B R L X i p q r : M.Domain} : Bifurcate_d (S := M) k B R L X i p q r ↔
    Bifurcate_d (S := A.N) (A.e k) (A.e B) (A.e R) (A.e L) (A.e X) (A.e i) (A.e p) (A.e q) (A.e r) := by
  let ρ : Env M 9 := ⟨![k,B,R,L,X,i,p,q,r],fun _ => k⟩
  exact (bifurcateRows_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (bifurcateRows_delta ..) ρ).trans
      (bifurcateRows_sat_l A.map.zfc.1 _ _ _ _ _ _ _ _ _ _))

theorem mask_iff {w E X : M.Domain} : Mask_d (S := M) w E X ↔
    Mask_d (S := A.N) (A.e w) (A.e E) (A.e X) := by
  let ρ : Env M 3 := ⟨![w,E,X],fun _ => w⟩
  exact (gradeMask_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (gradeMask_delta ..) ρ).trans
      (gradeMask_sat_l A.map.zfc.1 _ _ _ _))

theorem peel_iff {w E X Y i m n : M.Domain} : Peel_d (S := M) w E X Y i m n ↔
    Peel_d (S := A.N) (A.e w) (A.e E) (A.e X) (A.e Y) (A.e i) (A.e m) (A.e n) := by
  let ρ : Env M 7 := ⟨![w,E,X,Y,i,m,n],fun _ => w⟩
  exact (peelGrade_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (peelGrade_delta ..) ρ).trans
      (peelGrade_sat_l A.map.zfc.1 _ _ _ _ _ _ _ _))

theorem save_iff {k w B R L E Y X p q : M.Domain} : Save_d (S := M) k w B R L E Y X p q ↔
    Save_d (S := A.N) (A.e k) (A.e w) (A.e B) (A.e R) (A.e L) (A.e E) (A.e Y) (A.e X) (A.e p) (A.e q) := by
  let ρ : Env M 10 := ⟨![k,w,B,R,L,E,Y,X,p,q],fun _ => k⟩
  exact (saveGrades_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (saveGrades_delta ..) ρ).trans
      (saveGrades_sat_l A.map.zfc.1 _ _ _ _ _ _ _ _ _ _ _))

theorem rebase_iff {k B R L α p q : M.Domain} : Rebase_d (S := M) k B R L α p q ↔
    Rebase_d (S := A.N) (A.e k) (A.e B) (A.e R) (A.e L) (A.e α) (A.e p) (A.e q) := by
  let ρ : Env M 7 := ⟨![k,B,R,L,α,p,q],fun _ => k⟩
  exact (rebaseRows_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (rebaseRows_delta ..) ρ).trans
      (rebaseRows_sat_l A.map.zfc.1 _ _ _ _ _ _ _ _))

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)

theorem intervals {g : t.GradingData} (h : t.Coded g) :
    g.first.Intervals ∧ g.actual.Intervals := by
  have u := g.intervals₁ ((t.history h).intervals A.count t.T.wk)
  exact ⟨u,A.intervals_iff.mp u⟩

theorem patch_root (g : t.GradingData) {D X Y : M.Domain}
    (op : t.T.first.RootOpen A.length D)
    (h : g.first.Mask X) (fin : Finite_d (pairing A.P.z) A.P.ω X)
    (front : g.first.FrontOf A.length X) (back : g.first.BackOf A.length Y) :
    g.first.Patchable A.length Y D X :=
  g.first.patchable A.P.hw t.amalgamation.2.1 t.T.move op h fin front back

theorem decide (g : t.GradingData) {p m X D : A.N.Domain}
    (hm : A.N.mem m (A.e A.P.ω)) (fin : Finite_d (pairing A.map.zfc) (A.e A.P.ω) X)
    (hp : t.successorOrder.Has p)
    (dense : ∀ q, t.successorOrder.Has q → t.successorOrder.Le q p →
      ∃ r, A.N.mem r D ∧ t.successorOrder.Has r ∧ t.successorOrder.Le r q) :
    ∃ r, t.successorOrder.Has r ∧ t.successorOrder.Le r p ∧
      t.successorOrder.FiniteCover (A.e A.P.ω) D r ∧
      ∀ i, g.actual.Active i → A.N.mem i X → g.actual.KeepsAt i m p r :=
  g.actual.decide A.map.nat t.checked_combines hm fin hp dense

end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
