import Formalizations.CHBracket.ProgramTests
import Formalizations.CHBracket.RelativeExtension

/-!
# Choosing witnesses for internal tests

Collection first bounds the witnesses for the test. Separation on
the product with that bound produces a relation in the source.
Choice there gives a representative for the ultrapower.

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

namespace Programs
open YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport (pairing)
variable {S : Structure.{1}} {κ U D J w A B R F E H T L K I₀ G Q Z₀ N a b c d e g h i j k m n p q r s t x y z : S.Domain}

def kit (W : Frame (S := S) κ) : Certificate S :=
  let s := W.basic.1.2.2
  let t := s.choose_spec.choose_spec
  ⟨W.zfc.1,W.U,W.tr,⟨κ,W.mem⟩,W.basic.1.2.1,
    s.choose,s.choose_spec.choose,t.1,t.2.1,t.2.2.1,t.2.2.2⟩

variable {W : Frame (S := S) κ} (P : Index W)

theorem collect (d : S.mem L (kit W).D) (a : S.mem A W.U)
    (h : ∀ i, S.mem i A → ∃ x, S.mem x W.U ∧ Link_d S L x i) :
    ∃ B : W.X.Domain, (∀ x i, Rd_entry_d x i B.val → Link_d S L x i) ∧
      ∀ i, S.mem i A → ∃ x, S.mem x W.U ∧ Rd_entry_d x i B.val := by
  obtain ⟨Y,m,e⟩ := (kit W).instances.2 _ d _ a h
  let y : W.X.Domain := ⟨_,m⟩
  let u : W.X.Domain := ⟨_,a⟩
  obtain ⟨D,g⟩ := KP.kprod_exists_l W.base y u
  obtain ⟨T,b,t⟩ := (kit W).instances.1 L d _ D.property
  refine ⟨⟨T,b⟩,?_,?_⟩
  · rintro x i ⟨p,k,l⟩
    exact ⟨p,((t p).mp l).2,k⟩
  intro i h
  obtain ⟨x,r,l⟩ := e i h
  have hx := W.down m r
  let X : W.X.Domain := ⟨_,hx⟩
  let I : W.X.Domain := ⟨_,W.down a h⟩
  obtain ⟨p,k⟩ := (kp_pair_l W.base).total X I
  have g₀ := (g p).mpr ⟨X,r,I,h,k⟩
  have k₀ := (W.pair_iff p X I).mp k
  obtain ⟨q,z,b⟩ := l
  obtain rfl := kpair_unique_l S W.zfc.1 k₀ b
  exact ⟨x,hx,p.val,k₀,(t _).mpr ⟨g₀,z⟩⟩

theorem representative (d : S.mem L (kit W).D) (a : S.mem A P.D)
    (h : ∀ i, S.mem i A → ∃ x, S.mem x W.U ∧ Link_d S L x i) :
    ∃ f : P.Rep, ∀ i, S.mem i A → Link_d S L (P.val f i).val i := by
  obtain ⟨m,sub⟩ := P.internal _ a
  obtain ⟨B,b,e⟩ := collect d m h
  let ρ : Env W.X 1 := ⟨fun _ => B,fun _ => B⟩
  let φ : BinarySchema 1 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
  have read i x : φ.denote ρ i x ↔ Rd_entry_d x i B :=
    readₛ rd_entry0_sat_l W.base.1 ((ρ.push i).push x) .newest (.bound 1) (.bound 2)
  let u : W.X.Domain := ⟨A,m⟩
  obtain ⟨_,g,t,z⟩ := W.skolem φ ρ u (by
    intro i hi
    obtain ⟨x,hx,k⟩ := e _ hi
    let y : W.X.Domain := ⟨_,hx⟩
    exact ⟨y,(read _ _).mpr ((W.entry_iff y i B).mpr k)⟩)
  obtain ⟨f,s⟩ := P.extend t W.K
  refine ⟨f,fun i hi => ?_⟩
  let l : W.X.Domain := ⟨_,W.down m hi⟩
  exact b _ _ ((W.entry_iff (P.val f i) l B).mp
    ((read _ _).mp (z _ _ (s l (sub _ hi) hi))))

end Programs
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
