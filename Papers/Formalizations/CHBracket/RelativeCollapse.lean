import Formalizations.CHBracket.RelativeCongruence
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv

/-!
# Set-sized transitive ultrapowers inside the ambient model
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

structure Power {W : Frame (S := S) κ} (P : Index W) where
  U : S.Domain
  π : S.Domain
  collapse : Wc_map_d P.functions P.rel U π

def Index.power {W : Frame (S := S) κ} (P : Index W) {w} (h : S.IsOmega w) (c : P.Meets w) :
    Power P :=
  let t := wc_map_exists_l W.zf (P.wf h c)
  ⟨_,_,t.choose_spec.choose_spec⟩



namespace Power
variable {W : Frame (S := S) κ} {P : Index W} (V : Power P)
variable {n : ℕ}
abbrev tr := V.collapse.transitive
abbrev fn := V.collapse.function

def value (f : P.Rep) : S.Domain := (V.fn.2.1 (P.raw f) (P.raw_mem f)).choose

theorem hit (f : P.Rep) : S.mem (V.value f) V.U := (V.fn.2.1 _ (P.raw_mem f)).choose_spec.1

theorem entry (f : P.Rep) : Rd_entry_d (P.raw f) (V.value f) V.π :=
  (V.fn.2.1 _ (P.raw_mem f)).choose_spec.2

theorem read (f : P.Rep) {x} (m : Rd_entry_d (P.raw f) x V.π) : V.value f = x :=
  (fn0_function_l W.kp V.fn).1.2 _ _ _ (V.entry f) m

theorem covers {x} (h : S.mem x V.U) : ∃ f, V.value f = x := by
  obtain ⟨a,b,c⟩ := V.collapse.onto x h
  obtain ⟨f,rfl⟩ := P.realize b
  exact ⟨f,V.read f c⟩

theorem membership (f g : P.Rep) : S.mem (V.value f) (V.value g) ↔
    Rd_entry_d (P.raw f) (P.raw g) P.rel :=
  (V.collapse.member_l W.zf P.respects (V.entry f) (V.entry g)).symm

theorem mem_iff (f g : P.Rep) : S.mem (V.value f) (V.value g) ↔
    P.Big (fun i => W.X.mem (P.val f i) (P.val g i)) :=
  (V.membership _ _).trans (P.less _ _)

theorem eq_iff (f g : P.Rep) : V.value f = V.value g ↔
    P.Big (fun i => P.val f i = P.val g i) := by
  rw [← P.same_predecessors]
  constructor
  · intro e v
    exact (V.membership v f).symm.trans (by rw [e]; exact V.membership v g)
  intro t
  have l (v) := (V.membership v f).trans ((t v).trans (V.membership v g).symm)
  apply W.zfc.1.eq_of_same_members
  intro x
  constructor
  · intro m
    obtain ⟨v,rfl⟩ := V.covers (V.tr _ (V.hit f) _ m)
    exact (l _).mp m
  intro m
  obtain ⟨v,rfl⟩ := V.covers (V.tr _ (V.hit g) _ m)
  exact (l _).mpr m

abbrev X := part S V.U ⟨_,V.hit (P.fixed W.K)⟩
abbrev tag (f : P.Rep) : V.X.Domain := ⟨_,V.hit f⟩
def j (x : W.X.Domain) : V.X.Domain := V.tag (P.fixed x)

theorem onto : Function.Surjective V.tag := by
  intro x
  obtain ⟨f,h⟩ := V.covers x.property
  exact ⟨_,Subtype.ext h⟩

theorem los (φ : Formula 1 n) (b : φ.FreeClosed) (r : Fin n → P.Rep) (ρ : Env V.X n)
    (h : ∀ j, ρ.bound j = V.tag (r j)) :
    Formula.satisfies ρ φ ↔ P.Big (fun i => Formula.satisfies (P.sample r i) φ) :=
  P.los (Q := V.X) V.tag V.onto V.membership φ b r ρ h

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
