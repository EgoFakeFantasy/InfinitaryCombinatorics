import LaverColumns

/-! Uniform bounds on a subtree with no barrier of the required colour. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S
variable {X Y F J Q K L C W H E c a b i j k n l d f g h z y o P w : M.Domain}

variable {N U G : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Fenced_d / fenced_m (ω A H p k t) in M using I :=
  ⟪∀ n ∈ ω, trail_sat_l(ω,A,H,p,t,n) → n ∈ k⟫

/-- For a fixed stem, look at *all* choices of digits in the
remaining immediate children. An unbounded union would contain
a requested digit and hence a further cone on which we can stop. -/
theoremₛ child_bound (hw : M.IsOmega ω) (pos : order) (m : aux)
    (hp : M.mem p A) (ht : M.mem t p)
    (bad : ¬ CanPave_d pairs ω S A D p t)
    (hit : ∀ i, M.mem i ω → (∀ j, M.mem j ω →
      ∃ n, M.mem n ω ∧ M.mem j n ∧ Further_d pairs ω A H p t i n) →
        ∃ a, M.mem a ω ∧ M.mem i a ∧ ∃ v, M.mem v p ∧
          Fseq_end_d pairs ω v t a ∧ CanPave_d pairs ω S A D p v) :
    ∃ i k, M.mem i ω ∧ M.mem k ω ∧
      ∀ a, M.mem a ω → M.mem i a → ∀ v, M.mem v p → Fseq_end_d pairs ω v t a →
        ¬ CanPave_d pairs ω S A D p v ∧ Fenced_d pairs ω A H p k v := by
  obtain_dep ⟨i,hi,cut⟩ := pave_cut Z hw pos m hp ht bad
  have no : ¬ ∀ j, M.mem j ω → ∃ n, M.mem n ω ∧ M.mem j n ∧
      Further_d pairs ω A H p t i n := by
    intro many
    obtain_dep ⟨a,ha,ia,v,hv,ext,yes⟩ := hit i hi many
    exact cut a ha ia v hv ext yes
  obtain_dep ⟨j,h⟩ := Classical.not_forall.mp no
  obtain_dep ⟨hj,few⟩ := Classical.not_imp.mp h
  obtain_dep ⟨k,s,hk⟩ := hw.1.2 j hj
  refine ⟨i,k,hi,hk,fun a ha ia v hv ext => ⟨cut a ha ia v hv ext,?_⟩⟩
  intro n hn yes
  rcases (hw.isOrdinal kp).wellOrder.linear.compare n hn j hj with eq | nj | jn
  · exact (s n).mpr (.inr eq)
  · exact (s n).mpr (.inl nj)
  exact (few ⟨n,hn,jn,a,ha,ia,v,hv,ext,yes⟩).elim

/-- An unsuccessful root can be thinned to a whole tree on which
the same bound works at every stem. Each local bound is first
stabilized, so it never has to be added to the previous one. -/
theoremₛ bounded_tree (hw : M.IsOmega ω) (pos : order) (m : aux)
    (hp : M.mem p A) (ht : M.mem t p) (split : Miller.Split_d pairs ω p t)
    (bad : ¬ CanPave_d pairs ω S A D p t)
    (block : ∀ x, M.mem x p → ¬ CanPave_d pairs ω S A D p x →
      ∃ i k, M.mem i ω ∧ M.mem k ω ∧
        ∀ a, M.mem a ω → M.mem i a → ∀ v, M.mem v p → Fseq_end_d pairs ω v x a →
          ¬ CanPave_d pairs ω S A D p v ∧ Fenced_d pairs ω A H p k v) :
    ∃ k, M.mem k ω ∧ ∃ r, M.mem r A ∧ M.MemberSubset r p ∧
      Trunk_d pairs ω r t ∧ Ends_d M ω A H k r := by
  obtain_dep ⟨i,k,hi,hk,first⟩ := block t ht bad
  have root : Fenced_d pairs ω A H p k t := by
    intro n hn trail
    obtain_dep ⟨a,ha,ia,v,hv,ext,c⟩ := trail_child Z hw pos m trail hi
    exact (first a ha ia v hv ext).2 n hn c
  obtainₛ G,law := ⟪x ∈ p | ¬ canPave_sat_l(ω,S,A,D,p,x) ∧
    fenced_sat_l(ω,A,H,p,k,x)⟫ using pairs
  obtain_dep ⟨r,hr,rp,stem,stay⟩ := prune Z hw pos m hp ht ((law t).mpr ⟨ht,bad,root⟩) (by
    intro x xp tx gx n hn
    obtain ⟨_,fail,fence⟩ := (law x).mp gx
    obtain_dep ⟨b,l,hb,hl,cut⟩ := block x xp fail
    obtain_dep ⟨j,hj,st⟩ := stabilize Z hw pos m hp xp H l hl
    obtain_dep ⟨c,hc,bc,jc⟩ := above_two Z hw hb hj
    obtain_dep ⟨d,hd,cd,nd⟩ := above_two Z hw hc hn
    obtain_dep ⟨a,ha,da,u,hu,ext⟩ := fork Z hw pos m hp split x xp tx d hd
    have lt := ((hw.isOrdinal kp).mem ha).transitive
    have ca := lt d da c cd
    obtain ⟨no,few⟩ := cut a ha (lt c ca b bc) u hu ext
    refine ⟨a,ha,lt d da n nd,u,hu,ext,(law u).mpr ⟨hu,no,?_⟩⟩
    intro e he trail
    exact fence e he (st e (few e he trail) ⟨a,ha,lt c ca j jc,u,hu,ext,trail⟩))
  refine ⟨k,hk,r,hr,rp,stem,?_⟩
  intro n hn kn q hq qr mark
  obtain_dep ⟨_,_,u,tr⟩ := trees Z pos hq
  have tu := stem_le Z hw pos m hr stem (x := u) (by
    intro z hz
    obtain_dep ⟨a,ha,za,v,hv,ext⟩ := tr.2.2 u tr.1 (fun _ h => h) z hz
    exact ⟨a,ha,za,v,qr v hv,ext⟩)
  obtain_dep ⟨d,hd,qd,hit⟩ := mark
  have nk := ((law u).mp (stay u (qr u tr.1) tu)).2.2 n hn
    ⟨q,hq,go qr rp,tr,fun y hy yq =>
      ⟨y,hy,fun _ h => h,d,hd,go yq qd,hit⟩⟩
  exact KP.mem_irrefl_d kp n (((hw.isOrdinal kp).mem hn).transitive k kn n nk)

end Laver
end InfinitaryCombinatorics.CountableSupport
