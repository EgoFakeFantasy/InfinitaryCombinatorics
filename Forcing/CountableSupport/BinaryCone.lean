import BinaryUniform
import RowSeparative
import SuccessorBasis

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace BinaryTree
open YesMetaZFC.SetTheory.Descriptive
variable {ω B S A T p q r s t x y u v a n m k i j : M.Domain}
local_alias "sp" => Fseq_space_d pairs ω B S
local_alias "perf" => Perfect_d pairs ω B S

open Miller

/-- Both orders use actual subtrees and inclusion, with smaller trees
stronger. Silver also requires levelwise uniformity. -/
structure Order (I : kpair_convention_l.Interpretation M) (ω B S A T : M.Domain) (silver : Bool) : Prop where
  top : M.mem S A
  cond : ∀ p, M.mem p A ↔ Perfect_d I ω B S p ∧ (silver = true → Uniform_d I ω B p)
  edge : ∀ p q, Entry_d M p q T ↔ M.mem p A ∧ M.mem q A ∧ M.MemberSubset p q

variable {b : Bool}
local_alias "ord" => Order pairs ω B S A T b

theoremₛ sacks_order (pos : TreeFactor.TreeOrder_d (M := M) Sacks.test ω A T S) :
    ∃ B, Order pairs ω B S A T false := by
  obtain_dep ⟨B,h⟩ := (Sacks.read Z _ _ _).mp pos.1
  refine ⟨B,(pos.2.1 S).mpr ⟨fun _ e => e,pos.1⟩,fun p => ⟨?_,?_⟩,pos.2.2.2⟩
  · intro hp
    obtain_dep ⟨C,f⟩ := (Sacks.read Z _ _ _).mp ((pos.2.1 p).mp hp).2
    have eq := two_unique Z f.1 h.1
    subst C
    exact ⟨f,fun e => Bool.noConfusion e⟩
  exact fun hp => (pos.2.1 p).mpr ⟨hp.1.2.2.1.1,(Sacks.read Z _ _ _).mpr ⟨B,hp.1⟩⟩

theoremₛ silver_order (pos : TreeFactor.TreeOrder_d (M := M) Silver.test ω A T S) :
    ∃ B, Order pairs ω B S A T true := by
  obtain_dep ⟨B,h,_⟩ := (Silver.read Z _ _ _).mp pos.1
  refine ⟨B,(pos.2.1 S).mpr ⟨fun _ e => e,pos.1⟩,fun p => ⟨?_,?_⟩,pos.2.2.2⟩
  · intro hp
    obtain_dep ⟨C,f,g⟩ := (Silver.read Z _ _ _).mp ((pos.2.1 p).mp hp).2
    have eq := two_unique Z f.1 h.1
    subst C
    exact ⟨f,fun _ => g⟩
  exact fun hp => (pos.2.1 p).mpr ⟨hp.1.2.2.1.1,(Silver.read Z _ _ _).mpr ⟨B,hp.1,hp.2 rfl⟩⟩

theoremₛ narrow (hw : M.IsOmega ω) (pos : ord) (hp : M.mem p A) (hs : M.mem s p) :
    ∃ q, M.mem q A ∧ ∀ t, M.mem t q ↔ M.mem t p ∧ Cone_d M s t := by
  obtain ⟨h,un⟩ := (pos.cond p).mp hp
  have tree := h.2.2.1
  obtainₛ q,law := ⟪t ∈ p | Miller.cone_sat_l(s,t)⟫
  have sub : M.MemberSubset q p := fun t ht => ((law t).mp ht).1
  have perfect : perf q := by
    obtain_dep ⟨o,ho,empty⟩ := h.2.2.2.1
    refine ⟨h.1,h.2.1,⟨go sub tree.1,?_⟩,
      ⟨o,(law o).mpr ⟨ho,.inl (fun x hx => (empty x hx).elim)⟩,empty⟩,?_⟩
    · intro t ht u us ut
      refine (law u).mpr ⟨tree.2 t (sub t ht) u us ut,?_⟩
      rcases ((law t).mp ht).2 with ts | st
      · exact .inl (go ut ts)
      exact comparable Z hw h.2.1 us (tree.1 s hs) (tree.1 t (sub t ht)) ut st
    intro t ht
    obtain_dep ⟨u,hu,tu,su⟩ : ∃ u, M.mem u p ∧ M.MemberSubset t u ∧ M.MemberSubset s u := by
      rcases ((law t).mp ht).2 with ts | st
      · exact ⟨s,hs,ts,fun _ e => e⟩
      exact ⟨t,sub t ht,fun _ e => e,st⟩
    obtain_dep ⟨v,hv,uv,split⟩ := h.2.2.2.2 u hu
    refine ⟨v,(law v).mpr ⟨hv,.inr (go su uv)⟩,go tu uv,?_⟩
    intro a ha
    obtain_dep ⟨w,wh,e⟩ := split a ha
    exact ⟨w,(law w).mpr ⟨wh,.inr (go (go su uv) (Fseq_end_d.subset_l pairs e))⟩,e⟩
  refine ⟨q,(pos.cond q).mpr ⟨perfect,?_⟩,law⟩
  rintro silver n hn x hx y hy lx ly a ha ⟨v,hv,last⟩
  by_cases sy : M.MemberSubset s y
  · obtain_dep ⟨u,hu,e⟩ := un silver n hn x (sub x hx) y (sub y hy) lx ly a ha ⟨v,sub v hv,last⟩
    exact ⟨u,(law u).mpr ⟨hu,.inr (go sy (Fseq_end_d.subset_l pairs e))⟩,e⟩
  have ys := ((law y).mp hy).2.resolve_right sy
  have comp : M.MemberSubset x y ∨ M.MemberSubset y x := by
    rcases ((law x).mp hx).2 with xs | sx
    · exact comparable Z hw h.2.1 (tree.1 x (sub x hx)) (tree.1 y (sub y hy)) (tree.1 s hs) xs ys
    exact .inr (go ys sx)
  have eq := same_on_cone Z hw h.2.1 (tree.1 x (sub x hx)) (tree.1 y (sub y hy)) lx ly comp
  exact ⟨v,hv,eq ▸ last⟩

theoremₛ contains (hw : M.IsOmega ω) (h : perf p) (ss : M.mem s S)
    (law : ∀ t, M.mem t p → Cone_d M s t) : M.mem s p := by
  obtain_dep ⟨n,hn,fs⟩ := (h.2.1 s).mp ss
  obtain_dep ⟨o,ho,_⟩ := h.2.2.2.1
  obtain_dep ⟨t,ht,len,_⟩ := through Z hw h ho hn
  have eq := same_on_cone Z hw h.2.1 (h.2.2.1.1 t ht) ss len (length Z hw hn fs) (law t ht)
  exact eq ▸ ht

theoremₛ separative (hw : M.IsOmega ω) (pos : ord) : Separative_d M A T := by
  intro p hp q hq cmp
  refine (pos.edge p q).mpr ⟨hp,hq,?_⟩
  intro s hs
  obtain_dep ⟨u,hu,cut⟩ := narrow Z hw pos hp hs
  obtain_dep ⟨v,hv,vu,vq⟩ := cmp u hu ((pos.edge u p).mpr ⟨hu,hp,fun t ht => ((cut t).mp ht).1⟩)
  exact ((pos.edge v q).mp vq).2.2 s (contains Z hw ((pos.cond v).mp hv).1
    (((pos.cond p).mp hp).1.2.2.1.1 s hs)
    (fun t ht => ((cut t).mp (((pos.edge v u).mp vu).2.2 t ht)).2))

theoremₛ size (hw : M.IsOmega ω) (pos : ord) {P κ}
    (power : M.IsPowerSetOf P ω) (cap : M.CardinalLessOrEqual pairs P κ) :
    M.CardinalLessOrEqual pairs A κ := by
  have h := ((pos.cond S).mp pos.top).1
  have count := ZF.countable_fseq_l pairs zf hw (ZF.exists_inclusionInjection zf pairs
    ((hw.isOrdinal kp).transitive.memberSubset (two_nat Z hw h.1))) h.2.1
  obtain_dep ⟨f,hf⟩ := count
  obtainₛ Q,pq := ⟪𝒫(S)⟫
  obtain_dep ⟨g,hg⟩ := ZF.power_injection_l pairs zf pq power hf
  have sub : M.MemberSubset A Q := fun p hp => (pq p).mpr ((pos.cond p).mp hp).1.2.2.1.1
  obtain_dep ⟨l,hl⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨j,hj⟩ := ZF.exists_compositionInjection zf pairs hl hg
  obtain_dep ⟨k,hk⟩ := cap
  exact ZF.exists_compositionInjection zf pairs hj hk

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
