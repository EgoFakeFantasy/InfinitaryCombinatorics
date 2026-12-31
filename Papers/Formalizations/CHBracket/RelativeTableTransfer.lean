import Formalizations.CHBracket.RelativeSeed
import Formalizations.CHBracket.RelativeWideTrace
import Formalizations.CHBracket.RelativeEvaluation

/-!
# Reading a binary relation from the first power in the source

The value of a representative can be any set. Its trace on the
fixed square is an actual set of pairs in the source. There is no
assumption that the original table comes from the diagonal range.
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
variable {W : Frame (S := S) κ} (A : Power W.single)

theorem entry_fixed (f : W.single.Rep) {i j} (m : S.mem i κ) (n : S.mem j κ) :
    Rd_entry_d i j (A.value f) ↔
      W.single.Big (fun x => Rd_entry_d i j (W.single.val f x).val) := by
  let a : W.X.Domain := ⟨_,W.small m⟩
  let b : W.X.Domain := ⟨_,W.small n⟩
  have t := A.los_entry (W.single.fixed a) (W.single.fixed b) f
  have l : A.value (W.single.fixed a) = i := A.fixes m
  have r : A.value (W.single.fixed b) = j := A.fixes n
  rw [l,r] at t
  refine t.trans (W.single.congr fun x k => ?_)
  rw [W.single.fixed_val _ k,W.single.fixed_val _ k]
  exact W.entry_iff _ _ _

theorem common_table {T} (r : S.mem T A.U) : ∃ G, S.mem G W.U ∧ S.MemberSubset G W.box ∧
    ∀ i j, S.mem i κ → S.mem j κ → (Rd_entry_d i j G ↔ Rd_entry_d i j T) := by
  obtain ⟨f,rfl⟩ := A.covers r
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  let F := f.graph
  obtain ⟨D,d⟩ := KP.kprod_exists_l K W.double.carrier W.K
  obtainₛ R, h := ⟪a ∈ D | ∃ p x, kpair0_sat_l(a,p,x) ∧ ∃ i j y,
    kpair0_sat_l(p,i,j) ∧ Rd_entry_d(x,y,F) ∧ Rd_entry_d(i,j,y)⟫ via sep
  have t : Table W.double.carrier W.K R (fun p x => ∃ i j y,
      KPair_d W.X p i j ∧ Rd_entry_d x y F ∧ Rd_entry_d i j y) := cut_table K d h
  obtain ⟨G,c,u⟩ := W.wide_trace R.property
  refine ⟨_,c,fun _ m => ((u _).mp m).1,fun i j m n => ?_⟩
  rw [← W.pair_entry,u,and_iff_right (W.in_box m n),A.entry_fixed f m n]
  refine W.single.congr fun x k => ?_
  let p : W.X.Domain := ⟨_,W.down W.box_mem (W.in_box m n)⟩
  let l : W.X.Domain := ⟨_,W.small k⟩
  refine (W.entry_iff p l R).symm.trans ((t.2 p l).trans
    ((and_iff_right (W.in_box m n)).trans ((and_iff_right k).trans ?_)))
  constructor
  · rintro ⟨i',j',y,e,a,b⟩
    obtain ⟨v,w⟩ := (kp_pair_l W.kp).injective ((W.pair_iff _ _ _).mp e) (W.paired i j)
    have y' : W.single.val f x = y := W.single.read_at f a
    rw [y',← v,← w]
    exact (W.entry_iff _ _ _).mp b
  intro a
  let v : W.X.Domain := ⟨_,W.small m⟩
  let w : W.X.Domain := ⟨_,W.small n⟩
  exact ⟨v,w,_,(W.pair_iff _ _ _).mpr (W.paired _ _),W.single.eval_at f l k,
    (W.entry_iff _ _ _).mpr a⟩

theorem kpair {P : Index W} (V : Power P) (p i j : V.X.Domain) : KPair_d V.X p i j ↔ KPair_d S p.val i.val j.val := by
  let ρ : Env V.X 3 := ⟨![p,i,j],fun _ => p⟩
  exact (kpair0_sat_l V.ext ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((V.delta (kpair0_delta_l _ _ _) ρ).trans (kpair0_sat_l W.zfc.1 _ _ _ _))

theorem old_table {T} (r : S.mem T W.U) : ∃ G, S.mem G A.U ∧ S.MemberSubset G W.box ∧
    ∀ i j, S.mem i κ → S.mem j κ → (Rd_entry_d i j G ↔ Rd_entry_d i j T) := by
  let Y := A.j ⟨T,r⟩
  let k : A.X.Domain := ⟨_,A.contains⟩
  have K := ZFCMinus.models_kp_l A.theory
  obtain ⟨D,d⟩ := KP.kprod_exists_l K k k
  obtainₛ G, t := ⟪p ∈ D | p ∈ Y⟫ via₀ K
  have s (p : A.X.Domain) : A.X.mem p D ↔ S.mem p.val W.box := by
    rw [d,W.box_iff]
    constructor
    · rintro ⟨i,m,j,n,h⟩
      exact ⟨_,m,_,n,(A.kpair _ _ _).mp h⟩
    rintro ⟨i,m,j,n,h⟩
    exact ⟨⟨_,A.tr _ A.contains _ m⟩,m,⟨_,A.tr _ A.contains _ n⟩,n,(A.kpair _ _ _).mpr h⟩
  refine ⟨_,G.property,fun p m =>
    (s ⟨_,A.tr _ G.property _ m⟩).mp ((t _).mp m).1,fun i j m n => ?_⟩
  let p := W.pair i j
  have v : S.mem p A.U := by
    obtain ⟨a,b⟩ := (kp_pair_l K).total (⟨i,A.tr _ A.contains _ m⟩ : A.X.Domain)
      (⟨j,A.tr _ A.contains _ n⟩ : A.X.Domain)
    have e : a.val = p := kpair_unique_l S W.zfc.1 ((A.kpair _ _ _).mp b) (W.paired i j)
    exact e ▸ a.property
  rw [← W.pair_entry]
  let z : A.X.Domain := ⟨_,v⟩
  have b : A.X.mem z D := (s _).mpr (W.in_box m n)
  refine (t z).trans ((and_iff_right b).trans ?_)
  have h := (W.pair_entry i j Y.val).trans (A.entry_fixed (W.single.fixed ⟨_,r⟩) m n)
  refine h.trans ⟨fun a => ?_,fun a => ?_⟩
  · obtain ⟨x,xm,q⟩ := W.single.point a
    rw [W.single.fixed_val _ xm] at q
    exact q
  exact W.single.all fun _ xm => by rw [W.single.fixed_val _ xm]; exact a

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
