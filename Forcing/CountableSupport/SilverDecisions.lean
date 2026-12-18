import SilverDigits

/-! Every old infinite set has arbitrarily late indices of each prefix parity. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Silver
open BinaryTree YesMetaZFC.SetTheory.Descriptive
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W κ γ δ α : M.Domain}
local_alias "poset" => BinaryTree.Order pairs w B S A T true

section
variable (I : kpair_convention_l.Interpretation M)

/-- The cone through a length-k word decides its parity. Use
the empty tag for even and any nonempty tag for odd. -/
set_predicate Tag_d / tag_m (w B z k p) in M using I :=
  ⟪∃ s ∈ p, Formula.satisfies_isFunctionFromTo_iff(s,k,B) ∧ (∀ t ∈ p, Miller.cone_sat_l(s,t)) ∧
    ∃ F, run_sat_l(w,s,F) ∧ (k ∈ F ↔ Formula.satisfies_isEmpty_iff(z))⟫

set_predicate Request_d / request_m (w B z X n p) in M using I :=
  ⟪∃ k ∈ X, n ∈ k ∧ tag_sat_l(w,B,z,k,p)⟫
end

/-- Compatible conditions cannot give conflicting answers. -/
theoremₛ agree {z'} (hw : M.IsOmega w) (pos : poset) (hk : M.mem k w)
    (hr : M.mem r A) (rp : M.MemberSubset r p) (rq : M.MemberSubset r q)
    (a : Tag_d pairs w B z k p) (b : Tag_d pairs w B z' k q) :
    (∀ x, ¬ M.mem x z) ↔ (∀ x, ¬ M.mem x z') := by
  obtain_dep ⟨s,_,fs,ps,F,sf,left⟩ := a
  obtain_dep ⟨t,_,ft,qt,H,th,right⟩ := b
  have tree := ((pos.cond r).mp hr).1
  have ss := (tree.2.1 s).mpr ⟨k,hk,fs⟩
  have ts := (tree.2.1 t).mpr ⟨k,hk,ft⟩
  have ht := contains Z hw tree ts (fun x hx => qt x (rq x hx))
  have eq := same_on_cone Z hw tree.2.1 ts ss (length Z hw hk ft)
    (length Z hw hk fs) (ps t (rp t ht))
  subst t
  exact left.symm.trans ((same_run Z hw hk fs sf th).trans right)

theoremₛ prescribe (hw : M.IsOmega w) (pos : poset) (hp : M.mem p A)
    (inf : InfiniteReal_d M w X) (hn : M.mem n w) (z : M.Domain) :
    ∃ q, M.mem q A ∧ Entry_d M q p T ∧ Request_d pairs w B z X n q := by
  obtain_dep ⟨i,hi,free⟩ := both Z hw pos hp
  obtain_dep ⟨a,ha,na,ia⟩ := above_two Z hw hn hi
  obtain_dep ⟨k,hk,ak⟩ := inf.2 a ha
  have ko := (hw.isOrdinal kp).mem (inf.1 k hk)
  obtain_dep ⟨s,t,F,H,hs,ht,fs,ft,sf,th,ne⟩ :=
    free k (inf.1 k hk) (ko.transitive a ak i ia)
  have pick u G (hu : M.mem u p) (fu : M.IsSetFunctionFromTo pairs u k B)
      (run : Run_d M w u G) (color : M.mem k G ↔ ∀ x, ¬ M.mem x z) :
      ∃ q, M.mem q A ∧ Entry_d M q p T ∧ Request_d pairs w B z X n q := by
    obtain_dep ⟨q,hq,law⟩ := narrow Z hw pos hp hu
    exact ⟨q,hq,(pos.edge q p).mpr ⟨hq,hp,fun x hx => ((law x).mp hx).1⟩,k,hk,
      ko.transitive a ak n na,u,(law u).mpr ⟨hu,.inl (fun _ h => h)⟩,fu,
      fun x hx => ((law x).mp hx).2,G,run,color⟩
  by_cases same : M.mem k F ↔ ∀ x, ¬ M.mem x z
  · exact pick s F hs fs sf same
  apply pick t H ht ft th
  constructor
  · intro yes x hx
    exact same ⟨fun kf => (ne ⟨fun _ => yes,fun _ => kf⟩).elim,fun h => (h x hx).elim⟩
  intro empty
  apply Classical.byContradiction
  intro no
  apply ne
  exact ⟨fun kf => (same ⟨fun _ => empty,fun _ => kf⟩).elim,fun h => (no h).elim⟩

theoremₛ decide_late (hw : M.IsOmega w) (pos : poset)
    {U : M.Domain → Prop} (gen : Generic_d M A T A U)
    (inf : InfiniteReal_d M w X) (hn : M.mem n w) (z : M.Domain) :
    ∃ p, U p ∧ ∃ k, M.mem k X ∧ M.mem n k ∧ Tag_d pairs w B z k p := by
  let ρ := (((((Definable.nilEnv w).push w).push B).push z).push X).push n
  let φ : UnarySchema 5 := {
    code := closedₛ request_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel p : φ.denote ρ p ↔ Request_d pairs w B z X n p :=
    readₛ request_sat_l pairs Z.1 (ρ.push p)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨p,hp,mark⟩ := Mathias.meet Z gen φ ρ (by
    intro p hp
    obtain_dep ⟨q,hq,qp,ok⟩ := prescribe Z hw pos hp inf hn z
    exact ⟨q,hq,qp,(rel q).mpr ok⟩)
  exact ⟨p,hp,(rel p).mp mark⟩

end Silver
end InfinitaryCombinatorics.CountableSupport
