import BinaryLevels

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

theoremₛ promote (st : M.MemberSubset s t) (e : Entry_d M i a s) : Entry_d M i a t := by
  obtain ⟨c,pair,hc⟩ := e
  exact ⟨c,pair,st c hc⟩

theoremₛ same_height (hw : M.IsOmega ω) (space : sp)
    (hs : M.mem s S) (ht : M.mem t S)
    (fs : M.IsSequenceOfLength pairs s n) (ft : M.IsSequenceOfLength pairs t n)
    (st : M.MemberSubset s t) : s = t := by
  have f := (at_length Z hw space hs fs).2
  have g := (at_length Z hw space ht ft).2
  exact ((ds_restrict_iff_l pairs f g.1).mpr st).eq Z.1
    ((ds_restrict_iff_l pairs g g.1).mpr (fun _ h => h))

theoremₛ same_on_cone (hw : M.IsOmega ω) (space : sp)
    (hs : M.mem s S) (ht : M.mem t S)
    (fs : M.IsSequenceOfLength pairs s n) (ft : M.IsSequenceOfLength pairs t n)
    (st : M.MemberSubset s t ∨ M.MemberSubset t s) : s = t :=
  st.elim (same_height Z hw space hs ht fs ft) (fun h => (same_height Z hw space ht hs ft fs h).symm)

theoremₛ initial (hw : M.IsOmega ω) (space : sp)
    (hs : M.mem s S) (ht : M.mem t S)
    (fs : M.IsSequenceOfLength pairs s n) (ft : M.IsSequenceOfLength pairs t m)
    (nm : M.MemberSubset n m) (st : M.MemberSubset s t ∨ M.MemberSubset t s) :
    M.MemberSubset s t := by
  rcases st with a | a
  · exact a
  have f := (at_length Z hw space hs fs).2
  exact shorter_prefix Z f (at_length Z hw space ht ft).2 f.1 (fun _ h => h) a nm

theoremₛ next_length (h : Fseq_end_d pairs ω u t a)
    (len : M.IsSequenceOfLength pairs t n) (succ : M.SuccessorOf m n) :
    M.IsSequenceOfLength pairs u m := by
  obtain_dep ⟨l,k,h⟩ := h
  have eq := Structure.IsSequenceOfLength.length_eq Z.1 h.prefix_sequence.2 len
  subst k
  exact h.length_successor.eq Z.1 succ ▸ h.source.2

theoremₛ child_at (hw : M.IsOmega ω) (h : perf p)
    (ht : M.mem t p) (e : Entry_d M i a t) :
    ∃ s, M.mem s p ∧ M.IsSequenceOfLength pairs s i ∧ ∃ v, M.mem v p ∧ Fseq_end_d pairs ω v s a := by
  have tree := h.2.2.1
  obtain_dep ⟨k,hk,f⟩ := (h.2.1 t).mp (tree.1 t ht)
  have ik := f.input_mem_of_pairMember e
  have hi := (hw.isOrdinal kp).transitive k hk i ik
  obtain_dep ⟨s,ss,fs,st⟩ := cut Z h.2.1 hi f (((hw.isOrdinal kp).mem hk).transitive i ik)
  obtain_dep ⟨j,v,hj,fv,last⟩ := ZF.fseq_end_exists_l pairs zf hw hi fs (f.output_mem_of_pairMember e)
  refine ⟨s,tree.2 t ht s ss st,length Z hw hi fs,v,tree.2 t ht v
    ((h.2.1 v).mpr ⟨j,hj,fv⟩) ?_,last⟩
  intro c hc
  obtain_dep ⟨l,x,cx⟩ := fv.1.1 c hc
  have lx : Entry_d M l x t := by
    rcases (Fseq_end_d.entries_l pairs Z.1 last fs.2.1 l x).mp ⟨c,cx,hc⟩ with old | ⟨rfl,rfl⟩
    · exact promote st old
    exact e
  obtain_dep ⟨d,dx,hd⟩ := lx
  exact ((pairs).unique cx dx).symm ▸ hd

variable (M : Structure.{u}) in
set_predicate Allowed_d / allowed_m (p t) in M :=
  ⟪∀ i a, entry_sat_l(i,a,t) → ∃ v ∈ p, entry_sat_l(i,a,v)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate AllWords_d / allWords_m (S p n) in M using I :=
  ⟪∀ t ∈ S, Formula.satisfies_isSequenceOfLength_iff(t,n) → allowed_sat_l(p,t) → t ∈ p⟫

/-- Uniformity lets us copy a digit from any branch of the same tree.
The induction includes words of nonstandard finite length. -/
theoremₛ from_digits (hw : M.IsOmega ω) (h : perf p) (un : Uniform_d pairs ω B p)
    (ht : M.mem t S) (ok : Allowed_d M p t) : M.mem t p := by
  have all : ∀ n, M.mem n ω → AllWords_d pairs S p n := by
    apply hw.induction (AllWords_d pairs S p)
    · obtainₛ L,law := ⟪n ∈ ω | allWords_sat_l(S,p,n)⟫ using pairs
      exact ⟨L,law⟩
    · intro o empty u _ len _
      obtain_dep ⟨e,he,emp⟩ := h.2.2.2.1
      have eq := Z.1.eq_of_same_members u e (fun c => by
        constructor
        · intro hc
          obtain_dep ⟨i,a,code⟩ := len.2.1.1 c hc
          exact (empty i ((len.2.2 i).mpr ⟨a,c,code,hc⟩)).elim
        exact fun hc => (emp c hc).elim)
      exact eq.symm ▸ he
    intro i hi ih j succ u us len digits
    have fu := (at_length Z hw h.2.1 us len).2
    obtain_dep ⟨a,ha,ia⟩ := fu.2.2 i succ.predecessor_mem
    obtain_dep ⟨s,ss,fs,su⟩ := cut Z h.2.1 hi fu (fun x hx => (succ x).mpr (.inl hx))
    have ls := length Z hw hi fs
    have hs := ih s ss ls (fun x b xb => digits x b (promote su xb))
    obtain_dep ⟨v,hv,iv⟩ := digits i a ia
    obtain_dep ⟨r,hr,lr,child⟩ := child_at Z hw h hv iv
    obtain_dep ⟨y,hy,last⟩ := un i hi r hr s hs lr ls a ha child
    have ext : Fseq_end_d pairs ω u s a :=
      ⟨j,i,⟨⟨(at_length Z hw h.2.1 us len).1,len⟩,hi,succ,⟨hi,ls⟩,
        (ds_restrict_iff_l pairs fs fu.1).mpr su,ia⟩⟩
    exact fseq_end_rebuild_l pairs Z.1 last ext ▸ hy
  obtain_dep ⟨n,hn,ft⟩ := (h.2.1 t).mp ht
  exact all n hn t ht (length Z hw hn ft) ok

theoremₛ uniform_of_digits (hw : M.IsOmega ω) (h : perf p)
    (closed : ∀ t, M.mem t S → Allowed_d M p t → M.mem t p) :
    Uniform_d pairs ω B p := by
  rintro n hn s _ t ht ls lt a ha ⟨u,hu,last⟩
  have ft := (at_length Z hw h.2.1 (h.2.2.1.1 t ht) lt).2
  obtain_dep ⟨j,v,hj,fv,ext⟩ := ZF.fseq_end_exists_l pairs zf hw hn ft ha
  refine ⟨v,closed v ((h.2.1 v).mpr ⟨j,hj,fv⟩) ?_,ext⟩
  intro i x ix
  rcases (Fseq_end_d.entries_l pairs Z.1 ext lt.2.2 i x).mp ix with old | fresh
  · exact ⟨t,ht,old⟩
  exact ⟨u,hu,(Fseq_end_d.entries_l pairs Z.1 last ls.2.2 i x).mpr (.inr fresh)⟩

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
