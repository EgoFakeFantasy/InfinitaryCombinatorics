import DiamondStationary

/-! # Jensen's diamond at every regular uncountable cardinal of L

The levels used for the recursion and for testing the least missed
pair may differ. The order on the former is an initial segment of
the order on the larger level used for the collapse. All sets,
cardinal comparisons and stationary sets are internal.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Diamond
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

/-- Construct the sequence for this particular stationary set. -/
theoremₛ construct (H₀ : M.Models ZFL) (base : Base (lZF H₀) ω κ)
    (stat : Oc_stationary_d κ S) : Exists_d κ S := by
  let Z := lZF H₀
  let I := pairs Z
  have hw := base.hw
  have vl := H₀.2 _ .constructible
  let f := fun _ : FreeVarId => κ
  have all := (vl_sat_l (ZF.modelsKP Z) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl f)
  obtainₛ P, pow := ⟪𝒫(κ)⟫
  obtainₛ B, cart := ⟪P × P⟫ using I
  obtainₛ K, pack := ⟪{P,B}⟫
  obtain ⟨α,A,W,l,ka⟩ := layers_cofinal Z hw all K
  have pa := l.tr hw _ ka _ ((pack _).mpr (.inl rfl))
  have ba := l.tr hw _ ka _ ((pack _).mpr (.inr rfl))
  have kA := l.tr hw _ pa _ ((pow κ).mpr (fun _ m => m))
  have sA := l.tr hw _ pa _ ((pow S).mpr stat.1)
  obtain ⟨D,d⟩ := run base (l.well hw) pow S
  refine ⟨P,D,pow,d.fn,d.sub,?_⟩
  have cover {i : M.Domain} (sub : M.MemberSubset i κ) (q : M.Domain)
      (b : Bad_d i S D q) : M.mem q A := by
    obtain ⟨x,C,k,xi,c,_⟩ := bad_iff.mp b
    exact l.tr hw _ ba _ ((cart _).mpr
      ⟨x,(pow _).mpr (fun _ m => sub _ (xi _ m)),C,
        (pow _).mpr (fun _ m => sub _ (c.1.1 _ m)),k⟩)
  intro x C xk club
  apply Classical.byContradiction
  intro miss
  obtain ⟨p₀,k⟩ := I.total x C
  have bad : Bad_d κ S D p₀ := bad_iff.mpr ⟨x,C,k,xk,club,miss⟩
  obtain ⟨p,h⟩ := first_ex Z (l.well hw) ⟨p₀,cover (fun _ m => m) _ bad,bad⟩
  obtainₛ J, pd := ⟪{A,D}⟫
  obtain ⟨τ,T,N,t,jt⟩ := layers_cofinal Z hw all J
  have at' := t.tr hw _ jt _ ((pd _).mpr (.inl rfl))
  have dt := t.tr hw _ jt _ ((pd _).mpr (.inr rfl))
  obtain ⟨E,ec,pts⟩ := windows H₀ base t (t.tr hw _ at' _ kA) (t.tr hw _ at' _ sA) dt p
  obtain ⟨i,is',ie⟩ := stat.2 _ ec
  obtain ⟨ik,lim,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ctx,u,v,tu,_,pq⟩ := pts _ ie
  exact ctx.guessed d ik is' lim l u v at' tu (cover (base.ord.transitive _ ik)) h pq

theoremₛ statement_models (H : M.Models ZFL) : M.SatisfiesSentence statement := by
  apply (statement_iff (lZF H)).mpr
  intro ω κ S hw unc reg stat
  exact construct H ⟨js_zfc_l (lZF H) (H.2 _ .constructible),hw,unc.2,reg⟩ stat

/-- ZF + V=L proves diamond on every stationary subset of every
uncountable regular cardinal. -/
theoremₛ statement_derives : Derives ZFL statement :=
  of_models (.zf .extensionality) fun _ => statement_models

/-- ZF proves the entire statement relativized to L. -/
theoremₛ statement_in_L_derives : Derives ZF (Thinning.inL statement) :=
  Square.in_L _ fun _ => statement_models


end InfinitaryCombinatorics.Jensen.Diamond
