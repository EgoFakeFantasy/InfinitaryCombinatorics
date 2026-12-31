import Formalizations.CHBracket.RelativeTableTransfer
import Formalizations.CHBracket.RelativeLiftSequence

/-!
# The whole list of sets transfers at once

The members of a sequence and the index set are internal. Selecting a
row of an arbitrary ambient list would require an extra hypothesis.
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

theorem Frame.square_ext (W : Frame (S := S) κ) {X Y}
    (x : S.MemberSubset X W.box) (y : S.MemberSubset Y W.box)
    (t : ∀ i j, S.mem i κ → S.mem j κ → (Rd_entry_d i j X ↔ Rd_entry_d i j Y)) : X = Y := by
  apply W.zfc.1.eq_of_same_members
  intro p
  by_cases m : S.mem p W.box
  · obtain ⟨i,a,j,b,h⟩ := (W.box_iff _).mp m
    rw [kpair_unique_l S W.zfc.1 h (W.paired i j),W.pair_entry,W.pair_entry]
    exact t i j a b
  exact iff_of_false (fun u => m (x p u)) (fun u => m (y p u))



namespace Power
variable {W : Frame (S := S) κ} (A : Power W.single)

theorem same_square {T} (s : S.MemberSubset T W.box) : S.mem T W.U ↔ S.mem T A.U := by
  constructor
  · intro m
    obtain ⟨_,b,d,t⟩ := A.old_table m
    exact W.square_ext d s t ▸ b
  intro m
  obtain ⟨_,b,d,t⟩ := A.common_table m
  exact W.square_ext d s t ▸ b

theorem rd {P : Index W} (V : Power P) (i j f : V.X.Domain) : Rd_entry_d i j f ↔ Rd_entry_d i.val j.val f.val := by
  let ρ : Env V.X 3 := ⟨![i,j,f],fun _ => f⟩
  exact (rd_entry0_sat_l V.ext ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((V.delta (rd_entry0_delta_l _ _ _) ρ).trans (rd_entry0_sat_l W.zfc.1 _ _ _ _))

theorem inner_separation : Sep_schema_d A.X := by
  intro n p ρ d
  have s := A.theory.2 _ (.separation p) ρ.free
  exact (Axioms.Schema.separation_sat_iff_d ρ p).mp
    ((Formula.satisfies_forallClosure_iff ρ.free (Axioms.Schema.separationCore p)).mp
      s ρ.bound) d

theorem flatten {G} (m : S.mem G A.U) :
    ∃ R, S.mem R W.U ∧ ∀ i j, S.mem i κ → S.mem j κ →
      (Rd_entry_d i j R ↔ ∃ Y, Rd_entry_d i Y G ∧ S.mem j Y) := by
  have K := ZFCMinus.models_kp_l A.theory
  have sep : Sep_schema_d A.X := A.inner_separation
  let k : A.X.Domain := ⟨_,A.contains⟩
  let F : A.X.Domain := ⟨_,m⟩
  obtain ⟨D,d⟩ := KP.kprod_exists_l K k k
  obtainₛ T, q := ⟪p ∈ D | ∃ i j, kpair0_sat_l(p,i,j) ∧
    ∃ Y, Rd_entry_d(i,Y,F) ∧ j ∈ Y⟫ via sep
  have t : Table k k T (fun i j => ∃ Y, Rd_entry_d i Y F ∧ A.X.mem j Y) := cut_table K d q
  obtain ⟨R,r,_,u⟩ := A.common_table T.property
  refine ⟨R,r,fun i j a b => ?_⟩
  let x : A.X.Domain := ⟨_,A.tr _ A.contains _ a⟩
  let y : A.X.Domain := ⟨_,A.tr _ A.contains _ b⟩
  refine (u i j a b).trans ((A.rd x y T).symm.trans ((t.2 x y).trans
    ((and_iff_right a).trans ((and_iff_right b).trans ?_))))
  constructor
  · rintro ⟨v,e,n⟩
    exact ⟨_,(A.rd _ _ _).mp e,n⟩
  rintro ⟨Y,⟨p,⟨s,l,w,j',h⟩,n⟩,e⟩
  have v := A.tr _ m _ n
  have z := A.tr _ v _ ((h _).mpr (.inr rfl))
  let a' : A.X.Domain := ⟨_,A.tr _ z _ ((j' Y).mpr (.inr rfl))⟩
  exact ⟨a',(A.rd _ _ _).mpr ⟨_,⟨s,l,w,j',h⟩,n⟩,e⟩

theorem array {g} (m : S.mem g A.U) (u : Sequence_d S κ g) (v : Subsets_d S κ κ g) :
    S.mem g W.U := by
  obtain ⟨R,r,t⟩ := A.flatten m
  obtain ⟨f,b,h,q⟩ := W.rows W.mem W.mem r
  have eq : g = f := by
    apply seq_eq W.zfc.1 u h
    intro i x e
    obtain ⟨j,n,z,k⟩ := u.1 _ e.choose_spec.2
    have a : S.mem i κ := ((kp_pair_l W.kp).injective e.choose_spec.1 k).1.symm ▸ n
    obtain ⟨y,p,_⟩ := h.2 _ a
    have s : x = y := by
      apply W.zfc.1.eq_of_same_members
      intro w
      rw [q _ _ (link.mp p) w]
      constructor
      · intro d
        have l := v i a _ (link.mpr e) w d
        exact ⟨l,(t _ _ a l).mpr ⟨_,e,d⟩⟩
      rintro ⟨l,k'⟩
      obtain ⟨Y,o,y'⟩ := (t _ _ a l).mp k'
      obtain ⟨_,_,c⟩ := u.2 _ a
      have ix := (c _ (link.mpr o)).symm.trans (c _ (link.mpr e))
      exact ix ▸ y'
    exact s.symm ▸ link.mp p
  exact eq.symm ▸ b

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
