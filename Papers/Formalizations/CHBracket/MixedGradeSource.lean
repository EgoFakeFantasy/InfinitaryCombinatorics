import Formalizations.CHBracket.MixedGrading
import Formalizations.CHBracket.MixedOpenTests

/-!
# Choosing a source containing the grading

Haoxuan Ye

The coding is fixed before taking the ultrapowers. The color table,
the marked set, both graded relations and any one additional light
parameter are captured simultaneously.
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

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)

structure Coded (g : t.GradingData) : Prop where
  marked : Cuts.Marked (pairing A.P.z) A.length g.E.val
  splits : BoxTable (S := M) A.length g.M.val (RawDuo_d (pairing A.P.z) A.P.F A.P.G t.F)
  grades : BoxTable (S := M) A.length g.N.val (RawGuard_d (pairing A.P.z) A.P.F A.P.G t.F A.P.b)

def history {g : t.GradingData} (h : t.Coded g) :
    Grading t.T.ground A.P t.F g.E.val g.M.val g.N.val :=
  ⟨A.D,A.V,A.last,t.repr,h.marked,h.splits,h.grades⟩

end Setup

theorem graded_under (extra : M.Domain → Prop)
    (supply : ∀ {B R L F}, Presentation (pairing A.P.z) A.length A.D A.V A.P.F B R L F →
      ∀ {y}, Light_d (pairing A.P.z) A.length y →
      ∃ T : Lifted M A.length A.P.ω, M.mem y T.W.U ∧
        T.ground.B = B ∧ T.ground.R = R ∧ T.ground.L = L ∧
        extra T.W.U ∧ ∃ V, V_d (pairing A.P.z) A.length V ∧ M.mem V T.W.U)
    {d c} (i : A.N.mem d (A.e A.P.ω))
    (a : ∃ n, A.N.mem n d) (u : Paint_d (pairing A.map.zfc) d (A.e A.length) c)
    {X} (l : Light_d (pairing A.P.z) A.length X) :
    ∃ e, A.e e = d ∧ ∃ t : A.Setup e c, M.mem X t.T.W.U ∧ extra t.T.W.U ∧ t.Ranked ∧
      ∃ g : t.GradingData, t.Coded g := by
  obtain ⟨e,k,rfl⟩ := (A.map.full _ _).mp i
  obtain ⟨_,j⟩ := a
  obtain ⟨n,b,_⟩ := (A.map.full _ _).mp j
  obtain ⟨B,R,L,F,p⟩ := A.P.presentation A.ready.2.1 A.last
  obtain ⟨W,w,v,r⟩ := Palette.normalize A.P A.last A.gen A.map A.ready k b u p
  obtain ⟨E,U,N,le,lu,ln,marked,kids,grades⟩ := make_grades A.P.z A.ready A.P.F A.P.G F A.P.b
  obtain ⟨Y,y,q,x,m⟩ := together A.P.z A.ready.1 w l
  obtain ⟨S,s,su,sn,z⟩ := together A.P.z A.ready.1 lu ln
  obtain ⟨J,j₀,je,js,t⟩ := together A.P.z A.ready.1 le (transitive_light A.P.z A.ready.1 s z)
  obtain ⟨K,a₀,ky,kj,d₀⟩ := together A.P.z A.ready.1 (transitive_light A.P.z A.ready.1 y m)
    (transitive_light A.P.z A.ready.1 j₀ t)
  obtain ⟨T,p₀,rfl,rfl,rfl,o,z₀⟩ := supply p (transitive_light A.P.z A.ready.1 a₀ d₀)
  have my := T.W.down p₀ ky
  have mj := T.W.down p₀ kj
  have ms := T.W.down mj js
  let table : T.Paint e := ⟨k,⟨W,T.W.down my q⟩,v⟩
  obtain ⟨C⟩ := T.tables
  obtain ⟨π⟩ := C.hom
  obtain ⟨H,g⟩ := C.handles π table
  let t₀ : A.Setup e c := ⟨⟨n,b⟩,u,T,F,p,
    p.generic (z := A.P.z) (A.P.stable A.last).1.order A.gen,table,r,C,π,H,g⟩
  let gr : Grading T.ground A.P F E U N := ⟨A.D,A.V,A.last,p,marked,kids,grades⟩
  let data : t₀.GradingData := ⟨⟨E,T.W.down mj je⟩,⟨U,T.W.down ms su⟩,⟨N,T.W.down ms sn⟩,
    gr.gradeSystem A.count A.ready.2.1.2.1.isLimitOrdinal T.wk⟩
  exact ⟨e,rfl,t₀,T.W.down my x,o,z₀,data,marked,kids,grades⟩

theorem graded_setup (h : A.Strong) {d c} (i : A.N.mem d (A.e A.P.ω))
    (a : ∃ n, A.N.mem n d) (u : Paint_d (pairing A.map.zfc) d (A.e A.length) c)
    {X} (l : Light_d (pairing A.P.z) A.length X) :
    ∃ e, A.e e = d ∧ ∃ t : A.Setup e c, M.mem X t.T.W.U ∧ t.Closed ∧
      ∃ g : t.GradingData, t.Coded g := by
  obtain ⟨e,j,t,m,o,v,r⟩ := A.graded_under (fun U => Short_d M U A.length)
    (fun p => A.P.short_lift h A.last p) i a u l
  exact ⟨e,j,t,m,t.closed o v,r⟩

theorem ranked_setup {d c} (i : A.N.mem d (A.e A.P.ω))
    (a : ∃ n, A.N.mem n d) (u : Paint_d (pairing A.map.zfc) d (A.e A.length) c)
    {X} (l : Light_d (pairing A.P.z) A.length X) :
    ∃ e, A.e e = d ∧ ∃ t : A.Setup e c, M.mem X t.T.W.U ∧ t.Ranked ∧
      ∃ g : t.GradingData, t.Coded g := by
  obtain ⟨e,j,t,m,_,v,r⟩ := A.graded_under (fun _ => True) (by
    intro B R L F p y f
    obtain ⟨T,x,r,s,t,v⟩ := A.P.lift_codes A.ready A.last p f
    exact ⟨T,x,r,s,t,True.intro,v⟩) i a u l
  exact ⟨e,j,t,m,v,r⟩

def GradedTests :=
  ∀ d, A.N.mem d (A.e A.P.ω) → (∃ n, A.N.mem n d) →
    ∀ c, Paint_d (pairing A.map.zfc) d (A.e A.length) c →
      ∀ X, Light_d (pairing A.P.z) A.length X →
        ∃ e, A.e e = d ∧ ∃ t : A.Setup e c, M.mem X t.T.W.U ∧ t.Closed ∧
          (∃ g : t.GradingData, t.Coded g) ∧ ∃ P : t.Product, ∃ H, P.Readings H

theorem graded_tests (h : A.Strong) : A.GradedTests := by
  intro d i a c p _ l
  obtain ⟨e,r,t,x,z,g⟩ := A.graded_setup h i a p l
  obtain ⟨P⟩ := t.product
  exact ⟨e,r,t,x,z,g,P,P.readings z⟩

end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
