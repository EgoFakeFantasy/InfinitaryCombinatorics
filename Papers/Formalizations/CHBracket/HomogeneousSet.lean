import Formalizations.CHBracket.LargeHistory

/-!
# The homogeneous subset in the internal Erdős–Rado argument

Take an uncountable fibre of the colouring towards the terminal
vertex. Its initial-cardinal enumeration yields a set of exactly
the requested size.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace ErdosRado
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

variable {w k c b H R : M.Domain}

theorem exact_subset (zf : M.Models ZF) (hk : FirstUncountable_d I w k)
    (hc : M.IsOrdinal c) (sub : M.MemberSubset H c) (big : ¬ M.CardinalLessOrEqual I H w) :
    ∃ A, M.MemberSubset A H ∧ M.Equinumerous I k A := by
  obtain ⟨μ,f,hm,hf⟩ := ZF.bounded_cardinal_l I zf hc (ZF.exists_inclusionInjection zf I sub)
  have le : M.MemberSubset k μ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf) hk.1.1 hm.1 with e|l|l
    · exact e ▸ fun _ h => h
    · exact hm.1.transitive _ l
    obtain ⟨g,hg⟩ := ZF.exists_inverseBijection zf I hf
    exact (big (compose I zf ⟨g,hg.1⟩ (hk.2.2 _ l))).elim
  obtain ⟨g,hg⟩ := compose I zf (ZF.exists_inclusionInjection zf I le) ⟨f,hf.1⟩
  obtain ⟨A,hA⟩ := ZF.exists_range_of_setFunction zf I hg.1.1 hg.1.2.1
  refine ⟨A,fun y hy => ?_,g,⟨⟨hg.1.1,hg.1.2.1,?_⟩,hg.2⟩,?_⟩
  · obtain ⟨x,hxy⟩ := (hA y).mp hy
    exact hg.1.output_mem_of_pairMember hxy
  · intro x hx
    obtain ⟨y,_,hxy⟩ := hg.1.2.2 x hx
    exact ⟨y,(hA y).mpr ⟨x,hxy⟩,hxy⟩
  intro y hy
  obtain ⟨x,hxy⟩ := (hA y).mp hy
  exact ⟨x,hg.1.input_mem_of_pairMember hxy,hxy⟩

variable (z : M.Models ZFC)
include z

theorem fibre (hw : M.IsOmega w) (large : ¬ M.CardinalLessOrEqual I H w)
    (total : ∀ x, M.mem x H → ∃ n, M.mem n w ∧ Edge_d I R x b n) :
    ∃ n, M.mem n w ∧ ∃ D, (∀ x, M.mem x D ↔ M.mem x H ∧ Edge_d I R x b n) ∧
      ¬ M.CardinalLessOrEqual I D w := by
  have zf := ZFC.models_zf_l z
  let φ : BinarySchema 2 := {code := closedₛ (edge_m (.bound 3) .newest (.bound 2) (.bound 1))}
  let ρ : Env M 2 := ⟨![b,R],fun _ => w⟩
  have sat n x : φ.denote ρ n x ↔ Edge_d I R x b n := by
    rw [BinarySchema.denote_iff]
    unfold φ
    rw [Definitional.ClosedFormula.erase_of_open,edge_sat_l I zf.1]
    rfl
  by_contra no
  refine large (ZFC.countable_cover_l I z hw φ ρ
    (ZF.exists_inclusionInjection zf I (fun _ h => h)) ?_ ?_)
  · intro n hn D h
    exact by_contra fun bad => no
      ⟨n,hn,D,fun x => (h x).trans (and_congr_right fun _ => sat n x),bad⟩
  intro x hx
  obtain ⟨n,hn,e⟩ := total x hx
  exact ⟨n,hn,(sat n x).mpr e⟩

theorem homogeneous {P} (hw : M.IsOmega w) (hk : FirstUncountable_d I w k)
    (hc : M.IsOrdinal c) (power : M.IsPowerSetOf P w)
    (big : ¬ M.CardinalLessOrEqual I c P) (paint : Paint_d I w c R) :
    ∃ A, M.MemberSubset A c ∧ M.Equinumerous I k A ∧ ∃ n, M.mem n w ∧
      ∀ x, M.mem x A → ∀ y, M.mem y A → x ≠ y → Edge_d I R x y n := by
  have zf := ZFC.models_zf_l z
  obtain ⟨b,hb,H,h,large⟩ := uncountable I z hw hc power big paint
  have sub : M.MemberSubset H c := fun x hx => hc.transitive b hb x (h.1 x hx)
  obtain ⟨n,hn,D,d,many⟩ := fibre I z hw large
    (fun x hx => (paint x (sub x hx) b hb).1)
  have dc : M.MemberSubset D c := fun x hx => sub x ((d x).mp hx).1
  obtain ⟨A,l,e⟩ := exact_subset I zf hk hc dc many
  have a : M.MemberSubset A c := fun x hx => dc x (l x hx)
  have forward x (hx : M.mem x A) y (hy : M.mem y A) (xy : M.mem x y) :
      Edge_d I R x y n := by
    obtain ⟨u,v⟩ := (d x).mp (l x hx)
    have t := ((d y).mp (l y hy)).1
    exact (h.2 y (h.1 y t)).mp t x xy u n hn v
  refine ⟨A,a,e,n,hn,fun x hx y hy ne => ?_⟩
  rcases hc.compare_eq_l zf.1 (a x hx) (a y hy) with rfl|xy|yx
  · exact (ne rfl).elim
  · exact forward _ hx _ hy xy
  exact (paint _ (a y hy) _ (a x hx)).2.1 n hn (forward _ hy _ hx yx)

end ErdosRado

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
