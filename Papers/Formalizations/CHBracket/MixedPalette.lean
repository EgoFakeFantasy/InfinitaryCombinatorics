import Formalizations.CHBracket.ColorContinuations

/-!
# Every colouring yields a product partition on the same ground

The input relation lives in the actual extension. Its palette, table,
both ultrapowers, and the product partition are selected in that order.
Any additional small ground parameter may be included in the source.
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
open Cuts

structure Setup (A : Mixed M) (d : M.Domain) (c : A.N.Domain) where
  inhabited : ∃ a, M.mem a d
  paint : Paint_d (pairing A.map.zfc) (A.e d) (A.e A.length) c
  T : Lifted M A.length A.P.ω
  F : M.Domain
  repr : Presentation (pairing A.P.z) A.length A.D A.V A.P.F T.ground.B T.ground.R T.ground.L F
  gen : Generic_d M T.ground.B T.ground.R T.ground.B (Presentation.Image F A.U)
  table : T.Paint d
  recovers : Palette.Recovers A.P A.e A.map d table.A.val F c
  C : T.Tables
  π : Hom C.marking
  H : M.Domain
  handles : C.Handles π table H

def Palettes : Prop :=
  ∀ d, A.N.mem d (A.e A.P.ω) → (∃ a, A.N.mem a d) →
    ∀ c, Paint_d (pairing A.map.zfc) d (A.e A.length) c →
      ∀ X, Light_d (pairing A.P.z) A.length X →
        ∃ e, A.e e = d ∧ ∃ t : A.Setup e c, M.mem X t.T.W.U

theorem palettes : A.Palettes := by
  rintro d i ⟨a,j⟩ c u X l
  obtain ⟨e,k,rfl⟩ := (A.map.full _ _).mp i
  obtain ⟨n,b,_⟩ := (A.map.full _ _).mp j
  obtain ⟨T,W,F,x,p,g,v,r⟩ := Palette.locate A.P A.last A.gen A.map A.ready k b u l
  let table : T.Paint e := ⟨k,W,v⟩
  obtain ⟨C⟩ := T.tables
  obtain ⟨π⟩ := C.hom
  obtain ⟨H,h⟩ := C.handles π table
  exact ⟨e,rfl,⟨⟨n,b⟩,u,T,F,p,g,table,r,C,π,H,h⟩,x⟩

theorem setup {d c} (i : A.N.mem d (A.e A.P.ω)) (a : ∃ n, A.N.mem n d)
    (u : Paint_d (pairing A.map.zfc) d (A.e A.length) c) :
    ∃ e, A.e e = d ∧ Nonempty (A.Setup e c) := by
  have l := subset_light A.P.z A.ready.1 (A := A.length) (fun _ t => t)
  obtain ⟨e,v,t,_⟩ := A.palettes d i a c u _ l
  exact ⟨e,v,⟨t⟩⟩

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)

abbrev G := Presentation.Image t.F A.U

theorem partition : t.C.source.Partition d t.H := t.handles.2.1

theorem continuations {K} (s : M.MemberSubset K d) :
    ∃ U V, M.mem U t.T.D.U ∧ t.C.Band t.table K U ∧ t.π.Maps U V ∧
      t.C.source.Sum t.H K V ∧ ∀ W N E I D, t.C.Tree N E I D →
        t.C.Selected W I D V → t.C.Continuations t.π t.table K W N E I D :=
  t.handles.2.2 K s

end Setup
end Mixed

theorem consistent_palettes (h : Consistent strongTheory) :
    ∃ (M : Structure.{1}) (A : Mixed M), M.Models strongTheory ∧ M.Models preparedTheory ∧
      GenericExtension M A.N ∧ A.N.Models common ∧ A.Palettes := by
  obtain ⟨M,A,s,t,e,r⟩ := consistent_continuum h
  exact ⟨M,A,s,t,e,r,A.palettes⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
