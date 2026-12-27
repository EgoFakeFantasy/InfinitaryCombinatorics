import Formalizations.CHBracket.RelativeTower

/-!
# ZFC proves the tower assertion for every countably closed source

The starting ordinal, source, measure and internal natural numbers
are universally quantified. No large cardinal axiom is used in this
conditional derivation.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

set_predicate Towers_d / towers_m () bound in S :=
  ⟪∀ k U D w, start_sat_l(k) → Formula.satisfies_isOmega_iff(w) →
    countableSource_sat_l(U,k,w) → measure_sat_l(k,U,D) → tower_sat_l(k,U,D)⟫

def towers : Sentence := ⟨towers_m,towers_m_freeClosed⟩

def loadFrame (z : S.Models ZFC) (h : Start_d S κ) {w}
    (a : CountableSource_d (S := S) U κ w) (d : Measure_d S κ U D) :
    Frame (S := S) κ :=
  ⟨z,h,U,D,⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩,d⟩

theorem towers_of_zfc (z : S.Models ZFC) : S.SatisfiesSentence towers := by
  rw [Object.at_env _ S.nonempty.some]
  apply (towers_sat_l z.1 _).mpr
  intro k X Y w h b m d
  let W := loadFrame z h m d
  have c : OmegaClosed_d (S := S) W.U w := m.2.2.2.2
  exact Power.tower b c (W.single.power b (W.single_meets b c))
    (W.double.power b (W.double_meets b c))

theorem derive_towers : Derives ZFC towers := by
  apply Object.LargeModels.complete (.zf .extensionality)
  exact fun _ z => towers_of_zfc z

/-- A uniform supply of actual collapsed powers and elementary maps.
All three domains, both collapses and all four maps have ground codes. -/
def Diagrams (S : Structure.{1}) : Prop :=
  ∃ z : S.Models ZFC, ∃ k, Start_d S k ∧
    ∃ w V, S.IsOmega w ∧ V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))) k V ∧
      ∀ x, Light_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))) k x →
        ∃ W : Frame (S := S) k, S.mem V W.U ∧ S.mem x W.U ∧
          OmegaClosed_d (S := S) W.U w ∧ Tower_d (S := S) k W.U W.D ∧
          ∃ A : Power W.single, ∃ B : Power W.double, A.Diagram B ∧
            (∀ X, S.MemberSubset X k → (S.mem X W.U ↔ S.mem X A.U))

theorem diagrams (z : S.Models ZFC) (s : S.SatisfiesSentence hasSupply) : Diagrams S := by
  rw [Object.at_env _ S.nonempty.some] at s
  let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
  obtain ⟨k,h,w,V,b,t,u⟩ := (hasSupply_sat_l I z.1 _).mp s
  refine ⟨z,k,h,w,V,b,t,fun x m => ?_⟩
  obtain ⟨U,D,a,r,y,d⟩ := u x m
  let W := loadFrame z h a d
  have c : OmegaClosed_d (S := S) W.U w := a.2.2.2.2
  obtain ⟨A,B,l⟩ := W.diagram b c
  exact ⟨W,r,y,c,Power.tower b c A B,A,B,l,fun _ n => A.same_subsets n⟩

end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
