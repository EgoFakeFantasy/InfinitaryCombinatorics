import Formalizations.CHBracket.RelativeCritical
import Formalizations.CHBracket.RelativeEvaluation

/-!
# Reading the same witness in the two tests of Section 9

For a source table use the diagonal map. A table belonging only
to the first power is moved by the other projection. The witness
in the second test initially appears through the first projection,
which fixes it whenever it is an ordinal below the first image.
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

namespace Power
variable {W : Frame (S := S) κ} (A : Power W.single) (B : Power W.double)

theorem product_entry (f g h : W.double.Rep) :
    Rd_entry_d (B.value f) (B.value g) (B.value h) ↔
      W.single.Big (fun i => W.single.Big (fun j => Rd_entry_d
        (W.double.val f (W.pair i j)) (W.double.val g (W.pair i j))
        (W.double.val h (W.pair i j)))) := by
  let r : Fin 3 → W.double.Rep := ![f,g,h]
  let ρ : Env B.X 3 := ⟨B.tag ∘ r,fun _ => B.tag f⟩
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  have a : φ.IsDelta0 := rd_entry0_delta_l _ _ _
  have b : φ.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  exact (rd_entry0_sat_l W.zfc.1 (image_env_l B.forget ρ) (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((B.delta a ρ).symm.trans ((B.product_los φ b r ρ (fun _ => rfl)).trans
      (W.single.congr fun i _ => W.single.congr fun j _ =>
        rd_entry0_sat_l W.base.1 (W.double.sample r (W.pair i j))
          (.bound 0) (.bound 1) (.bound 2))))

theorem first_test (R : W.X.Domain) (f : W.single.Rep) :
    Rd_entry_d κ (A.value f) (A.j R).val ↔
      W.single.Big (fun i => Rd_entry_d i (W.single.val f i).val R.val) := by
  have t := A.los_entry W.single.identity f (W.single.fixed R)
  rw [A.seed] at t
  refine t.trans (W.single.congr fun i m => ?_)
  rw [W.single.fixed_val _ m,W.entry_iff,W.single.id_val m]

theorem lifted_test (g f : W.single.Rep) :
    Rd_entry_d κ (A.k B (A.tag f)).val (A.sigma B (A.tag g)).val ↔
      W.single.Big (fun i => Rd_entry_d i (A.j (W.single.val f i)).val (A.value g)) := by
  have e : B.value (W.left.pull W.single.identity) = κ := by
    have h := A.k_fixes B A.moves
    have u : A.tag W.single.identity = (⟨_,A.contains⟩ : A.X.Domain) := Subtype.ext A.seed
    rw [← u,A.k_tag] at h
    exact h
  have k := B.product_entry (W.left.pull W.single.identity) (W.left.pull f) (W.right.pull g)
  rw [e] at k
  rw [A.k_tag,sigma,W.right.on_tag]
  refine k.trans (W.single.congr fun i m => ?_)
  let x : W.X.Domain := ⟨_,W.small m⟩
  have h := A.los_entry (W.single.fixed x) (W.single.fixed (W.single.val f i)) g
  have q : A.value (W.single.fixed x) = i := A.fixes m
  rw [q] at h
  refine (W.single.congr fun j n => ?_).trans h.symm
  rw [lift_left W.single.identity m n,lift_left f m n,W.right.pull_val _ (W.in_box m n),W.snd_val m n,
    W.single.fixed_val _ n,W.single.fixed_val _ n]
  have l : W.single.val W.single.identity i = x := Subtype.ext (W.single.id_val m)
  rw [l]

theorem second_test (T : A.X.Domain) (f : W.single.Rep)
    (u : S.mem (A.value f) A.firstImage) :
    Rd_entry_d κ (A.value f) (A.sigma B T).val ↔
      W.single.Big (fun i => Rd_entry_d i (W.single.val f i).val T.val) := by
  obtain ⟨g,rfl⟩ := A.onto T
  have l := A.lifted_test B g f
  have e : (A.k B (A.tag f)).val = A.value f := A.k_fixes B u
  rw [e] at l
  have t : W.single.Big (fun i => S.mem (W.single.val f i).val κ) :=
    W.single.mono ((A.mem_iff f (W.single.fixed W.K)).mp u)
      fun _ m h => by rw [W.single.fixed_val _ m] at h; exact h
  have v (i) (m : S.mem (W.single.val f i).val κ) :
      (A.j (W.single.val f i)).val = (W.single.val f i).val := A.fixes m
  refine l.trans ⟨fun h => W.single.mono (W.single.both.mpr ⟨t,h⟩) ?_,
    fun h => W.single.mono (W.single.both.mpr ⟨t,h⟩) ?_⟩
  · exact fun i _ a => v i a.1 ▸ a.2
  exact fun i _ a => by rw [v i a.1]; exact a.2

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
