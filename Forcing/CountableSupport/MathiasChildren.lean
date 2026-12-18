import MathiasCompatibility

/-! Accepting and rejecting a fixed internal set of Mathias conditions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mathias
variable {ω top w z₀ o e N θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

section
variable (M : Structure.{u})

/-- A condition accepts D if D is dense below it. -/
set_predicate Accept_d / accept_m (A T D p) in M :=
  ⟪∀ q ∈ A, entry_sat_l(q,p,T) → ∃ r ∈ A, entry_sat_l(r,q,T) ∧ r ∈ D⟫

set_predicate Reject_d / reject_m (A T D s a) in M :=
  ⟪¬ ∃ b p, b ⊆ a ∧ p ∈ A ∧ kpair_sat_l(p,s,b) ∧ Accept_d(A,T,D,p)⟫

set_predicate Insert_d / insert_m (s n t) in M :=
  ⟪∀ x, x ∈ t ↔ x ∈ s ∨ Formula.satisfies_extensionalEq_iff_eq(x,n)⟫

set_predicate Child_d / child_m (A T D s n b) in M :=
  ⟪∃ t p, Insert_d(s,n,t) ∧ p ∈ A ∧ kpair_sat_l(p,t,b) ∧ Accept_d(A,T,D,p)⟫

set_predicate Stable_d / stable_m (A T D s a) in M :=
  ⟪Reject_d(A,T,D,s,a) ∧ ¬ ∃ n ∈ a, ∃ b, b ⊆ a ∧ Child_d(A,T,D,s,n,b)⟫

private set_predicate Select_d / select_m (A T D s a i L) in M :=
  ⟪∃ n b, kpair_sat_l(L,n,b) ∧ n ∈ a ∧ i ∈ n ∧ b ⊆ a ∧ Child_d(A,T,D,s,n,b)⟫

private set_predicate Follows_d / follows_m (L K) in M :=
  ⟪∃ n b m c, kpair_sat_l(L,n,b) ∧ kpair_sat_l(K,m,c) ∧ m ∈ b ∧ c ⊆ b⟫
end

theoremₛ child_pool (pos : Poset_d pairs ω A T top) (child : Child_d M A T D s n b) :
    (∀ x, M.mem x b → M.mem n x) ∧ Full_d M ω b := by
  obtain_dep ⟨t,p,ins,hp,pt,_⟩ := child
  have good := components Z pos pt hp
  exact ⟨good.2.2.2.2 n ((ins n).mpr (.inr rfl)),good.2.2.2.1⟩

/-- If every infinite tail offers an accepting one-point extension,
choose these extensions in order. Each next point and all remaining
reservoirs lie in the previous reservoir. -/
private theoremₛ select_sequence (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    (pool : StemPool_d pairs ω s a)
    (avail : ∀ c, M.MemberSubset c a → Full_d M ω c →
      ∃ n, M.mem n c ∧ ∃ b, M.MemberSubset b c ∧ Child_d M A T D s n b) :
    ∃ F X, M.IsSetFunctionFromTo pairs F ω X ∧
      (∀ i L, Entry_d M i L F → Select_d M A T D s a i L) ∧
      ∀ i j L K, M.mem i j → Entry_d M i L F → Entry_d M j K F → Follows_d M L K := by
  have choose i (hi : M.mem i ω) c (ca : M.MemberSubset c a) (big : Full_d M ω c) :
      ∃ K, Select_d M A T D s a i K ∧ ∃ m y, KPair_d M K m y ∧
        M.mem m c ∧ M.MemberSubset y c := by
    obtain_dep ⟨u,uc,inf,late⟩ := cut_above Z hw (shrink Z pool ca big) hi
    obtain_dep ⟨m,mu,y,yu,child⟩ := avail u (fun x hx => ca x (uc x hx)) inf
    obtain_dep ⟨K,km⟩ := (pairs).total m y
    exact ⟨K,⟨m,y,km,ca m (uc m mu),late m mu,fun x hx => ca x (uc x (yu x hx)),child⟩,
      m,y,km,uc m mu,fun x hx => uc x (yu x hx)⟩
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨L,first,_⟩ := choose o ho a (fun _ h => h) pool.2.2.2.1
  let ρ := (((((Definable.nilEnv ω).push A).push T).push D).push s).push a
  let φ : BinarySchema 5 := {
    code := closedₛ select_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i L : φ.denote ρ i L ↔ Select_d M A T D s a i L :=
    readₛ select_sat_l M Z.1 ((ρ.push i).push L)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  let ψ : UnarySchema (5+2) := { code := closedₛ follows_m (.bound 1) .newest }
  have move i U V : ψ.denote ((ρ.push i).push U) V ↔ Follows_d M U V :=
    readₛ follows_sat_l M Z.1 (((ρ.push i).push U).push V) (.bound 1) .newest
  obtain_dep ⟨X,F,fn,_,good,step⟩ := ZFC.class_indexed_choice_l pairs Z φ ψ ρ hw empty
    ((rel o L).mpr first) (by
      intro i j U hi ij ok
      obtain_dep ⟨n,b,un,_,_,ba,h⟩ := (rel i U).mp ok
      obtain_dep ⟨k,sk,hk⟩ := hw.1.2 i hi
      obtain_dep ⟨V,next,m,c,vm,mb,cb⟩ :=
        choose j (sk.eq Z.1 ij ▸ hk) b ba (child_pool Z pos h).2
      exact ⟨V,(rel j V).mpr next,(move i U V).mpr ⟨n,b,m,c,un,vm,mb,cb⟩⟩)
  let η := Definable.nilEnv ω
  let χ : BinarySchema 0 := {code := closedₛ follows_m (.bound 1) .newest}
  have read U V : χ.denote η U V ↔ Follows_d M U V :=
    readₛ follows_sat_l M Z.1 ((η.push U).push V) (.bound 1) .newest
  have chain := ZF.rel_chain_l pairs zf χ η hw fn (by
    intro U V W _ _ _ uv vw
    obtain_dep ⟨n,b,m,c,un,vm,_,cb⟩ := (read U V).mp uv
    obtain_dep ⟨_,_,r,y,v,wr,rc,yc⟩ := (read V W).mp vw
    obtain ⟨rfl,rfl⟩ := pairs.injective vm v
    exact (read U W).mpr ⟨n,b,r,y,un,wr,cb r rc,fun x hx => cb x (yc x hx)⟩) (by
    intro i j U V ij iu jv
    exact (read U V).mpr ((move i U V).mp (step i j U V ij iu jv)))
  exact ⟨F,X,fn,fun i U iu => (rel i U).mp (good i U iu),
    fun i j U V ij iu jv => (read U V).mp (chain i j U V ij iu jv)⟩

theoremₛ child_sequence (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    (pool : StemPool_d pairs ω s a)
    (avail : ∀ c, M.MemberSubset c a → Full_d M ω c →
      ∃ n, M.mem n c ∧ ∃ b, M.MemberSubset b c ∧ Child_d M A T D s n b) :
    ∃ c, M.MemberSubset c a ∧ Full_d M ω c ∧
      ∀ n, M.mem n c → ∃ b, Child_d M A T D s n b ∧
        ∀ m, M.mem m c → M.mem n m → M.mem m b := by
  obtain_dep ⟨F,X,fn,sel,chain⟩ := select_sequence Z hw pos pool avail
  obtainₛ c,law := ⟪x ∈ a | ∃ j K b, entry_sat_l(j,K,F) ∧ kpair_sat_l(K,x,b)⟫
  refine ⟨c,fun x hx => ((law x).mp hx).1,?_,?_⟩
  · intro i hi
    obtain_dep ⟨L,_,il⟩ := fn.2.2 i hi
    obtain_dep ⟨n,b,ln,na,above,_⟩ := sel i L il
    exact ⟨n,(law n).mpr ⟨na,i,L,b,il,ln⟩,above⟩
  intro n hn
  obtain_dep ⟨na,i,L,b,il,ln⟩ := (law n).mp hn
  obtain_dep ⟨_,_,l,_,_,_,child⟩ := sel i L il
  obtain ⟨rfl,rfl⟩ := pairs.injective ln l
  refine ⟨_,child,?_⟩
  intro m hm nm
  obtain_dep ⟨_,j,K,y,jk,km⟩ := (law m).mp hm
  have ord := hw.isOrdinal kp
  rcases ord.wellOrder.linear.compare i (fn.input_mem_of_pairMember il)
      j (fn.input_mem_of_pairMember jk) with eq | ij | ji
  · have eq := Z.1.eq_of_same_members i j eq
    subst j
    have eq := fn.1.2 i L K il jk
    subst K
    exact (KP.mem_irrefl_d kp n ((pairs.injective ln km).1.symm ▸ nm)).elim
  · obtain_dep ⟨_,_,_,_,u,v,mb,_⟩ := chain i j L K ij il jk
    obtain ⟨rfl,rfl⟩ := pairs.injective ln u
    obtain ⟨rfl,rfl⟩ := pairs.injective km v
    exact mb
  obtain_dep ⟨_,_,_,_,v,u,ny,_⟩ := chain j i K L ji jk il
  obtain ⟨rfl,rfl⟩ := pairs.injective ln u
  obtain ⟨rfl,rfl⟩ := pairs.injective km v
  obtain_dep ⟨_,_,k,_,_,_,h⟩ := sel j K jk
  obtain ⟨rfl,rfl⟩ := pairs.injective km k
  have mn := (child_pool Z pos h).1 n ny
  exact (KP.mem_irrefl_d kp n ((ord.mem (pool.2.1 n na)).transitive m mn n nm)).elim

end Mathias

end InfinitaryCombinatorics.CountableSupport
