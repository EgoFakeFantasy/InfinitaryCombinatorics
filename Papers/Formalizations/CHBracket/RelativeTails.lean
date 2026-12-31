import Formalizations.CHBracket.RelativeRows
import Formalizations.CHBracket.RelativeIndex

/-!
# Final segments for an internally complete measure

The sequence of complements of singletons is built inside the
source, even for a length far larger than its closure assumption.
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

namespace Frame
variable (W : Frame (S := S) κ)

theorem rectangle {R : W.X.Domain → W.X.Domain → Prop} {G : W.X.Domain}
    (t : Table W.K W.K G R) {i j} (a : S.mem i κ) (b : S.mem j κ) :
    Rd_entry_d i j G.val ↔ R ⟨i,W.small a⟩ ⟨j,W.small b⟩ :=
  (W.entry_iff ⟨_,W.small a⟩ ⟨_,W.small b⟩ G).symm.trans
    ((t.2 _ _).trans (and_iff_right a |>.trans (and_iff_right b)))

theorem singleton_table : ∃ R, S.mem R W.U ∧
    ∀ i j, S.mem i κ → S.mem j κ → (Rd_entry_d i j R ↔ j ≠ i) := by
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  obtain ⟨D,d⟩ := KP.kprod_exists_l K W.K W.K
  obtainₛ R, r := ⟪p ∈ D | ∃ i j, kpair0_sat_l(p,i,j) ∧ j ≠ i⟫ via sep
  have t : Table W.K W.K R (fun i j => j ≠ i) := cut_table K d r
  refine ⟨_,R.property,fun _ _ a b => (W.rectangle t a b).trans ?_⟩
  exact not_congr Subtype.val_inj.symm

theorem exclude {a} (m : S.mem a κ) : W.single.Big (fun i => ¬ S.mem i a) := by
  obtain ⟨R,r,u⟩ := W.singleton_table
  obtain ⟨g,b,t,f⟩ := W.rows (W.small m) W.mem r
  have v : Into_d S a g W.D := by
    intro i k A e
    have mi := W.ord.transitive _ m _ k
    obtain ⟨B,p,h⟩ := W.omit_point mi
    have eq : A = B := W.zfc.1.eq_of_same_members _ _ fun x =>
      (f i A (link.mp e) x).trans ((and_congr_right fun n => u i x mi n).trans (h x).symm)
    exact eq.symm ▸ p
  obtain ⟨C,c,l⟩ := W.complete _ m _ b t v
  refine ⟨_,c,fun i s k => ?_⟩
  obtain ⟨A,e,_⟩ := t.2 i k
  have h := ((l _).mp s).2 i k A e
  have y := (f i A (link.mp e) i).mp h
  exact (u i i y.1 y.1).mp y.2 rfl

theorem above {a} (m : S.mem a κ) : W.single.Big (fun i => S.mem a i) := by
  obtain ⟨b,u,h⟩ := (limit W.zf W.start).2.2 _ m
  apply W.single.mono (W.exclude u)
  intro i t q
  rcases KP.ordinal_trichotomy_l W.kp (W.ord.mem m) (W.ord.mem t) with rfl|e|e
  · exact False.elim (q h)
  · exact e
  exact False.elim (q ((W.ord.mem u).transitive _ h _ e))

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
