import MorassEarlierRows

/-! # Transporting the interval condition through a last source

For a strictly earlier comparison, cancellation forces an unvisited
interval to end before the last source. There the old diagram already
fills it. Only the last source needs a new check.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate StallsAt_d / stallsAt_m (G D S h i k g x a b) in M :=
  ⟪∀ t ∈ x, ∀ z d, rd_entry0_sat_l(t,z,g) → Located_d(S,i,t,k,d) →
    ∀ s ∈ h, k ∈ s → NoHit_d(G,i,h,z,s) →
    ∀ f v, Map_d(D,k,s,f) → rd_entry0_sat_l(a,v,f) →
      Edge_d(D,s,v,h,b) → Filled_d(f,d,a)⟫

set_predicate StallCut_d / stallCut_m (G D h S y b) in M :=
  ⟪∀ i ∈ h, ∀ g x k a, Recorded_d(G,i,h,g) → rd_entry0_sat_l(x,y,g) →
    Located_d(S,i,x,k,a) → StallsAt_d(G,D,S,h,i,k,g,x,a,b)⟫

theoremₛ Filled_d.share (fill : Filled_d f d a)
    (ctx : Stage Z D h) (sh : M.mem s h)
    (mf : Map_d D k s f) (mr : Map_d D k s r)
    (av : Rd_entry_d a v f) (av' : Rd_entry_d a v r) (da : M.mem d a) :
    Filled_d r d a := by
  intro u v' w du av'' uw wv
  obtain rfl := ctx.value sh mr av'' av'
  have du' := (ctx.agree sh mr mf av' av).2 _ da _ du
  obtain ⟨t,tw⟩ := fill _ _ _ du' av uw wv
  exact ⟨t,(ctx.agree sh mf mr av av').2 _ ((ctx.strict sh mf tw av).mpr wv) _ tw⟩

theoremₛ StallsAt_d.all (one : StallsAt_d G D S h j l g u b c)
    (ctx : Stage Z D n) (hn : M.mem h n)
    (prep : Prepared_d G D h S) (old : StallBelow_d G D h S)
    (law : NodeLaws_d G h) (agree : NodeAgreement_d G h)
    (src : LastSource_d G h y j u g) (lb : Located_d S j u l b)
    (e : Edge_d D l b h c) : StallCut_d G D h S y c := by
  obtain ⟨jh,m,uy,max⟩ := src
  intro i ih f x k a mf xy ka t tx z d tz kd s sh ks no r v mr av sv
  rcases max _ ih _ ⟨f,mf,xy⟩ with rfl|ij
  · obtain ⟨rfl,eq⟩ := agree _ ih _ _ _ _ _ mf m xy uy
    obtain rfl := (prep.1.rows ih ih ka lb).2.mp rfl
    obtain rfl := (prep.1.order ih ka lb).2.mp rfl
    exact one _ tx _ _ (eq _ tx _ tz) kd _ sh ks no _ _ mr av sv
  obtain ⟨p,mp,xu,read⟩ := prep.2.1 _ ih _ jh ij _ _ _ _ _ mf m xy uy
  obtain ⟨w,tw,wz⟩ := read _ tx _ tz
  have oh := ctx.ord.mem hn
  have sj : M.mem s j := by
    rcases oh.compare_eq_l Z.1 jh sh with eq|js|sj
    · exact (no _ jh ij (.inl eq) ⟨w,g,m,wz⟩).elim
    · exact (no _ jh ij (.inr js) ⟨w,g,m,wz⟩).elim
    exact sj
  have sl : M.mem s l := by
    obtain ⟨lh,le,_⟩ := prep.1.place jh lb
    rcases le with rfl|jl
    · exact sj
    exact (oh.mem lh).transitive _ jl _ sj
  exact old _ jh _ ij _ _ _ _ _ _ _ _ _ _ mp xu tx tw ka kd lb _ sj ks
    (no.descend law oh jh ⟨g,m,wz⟩) _ _ mr av (ctx.branch hn sl sv e)

theoremₛ Fan.virtual_stall (fan : Fan Z G D h S y Q i k g x a)
    (vp : VirtualPath_d G D h S i k g x a p)
    (num : Numbered Z D h P T w) (pb : Rd_entry_d p b T) (app : Append_d D h E w A)
    (read : ∀ k f, Rd_entry_d k f A ↔ Gate_d D h P T w k f) :
    StallsAt_d G E S h i k g x a b := by
  intro t tx z d tz kd s sh ks no f v mf av sv
  obtain ⟨r,m⟩ := fan.project sh ks
  obtain ⟨q,_,q₀⟩ := fan.get (fan.zy tx tz)
  obtain ⟨u,su⟩ := q₀.1.get sh
  have pin : AnchorAt_d G D h S i k g s t z d q u := ⟨tz,kd,q₀,su⟩
  have du := fan.carry m tx pin
  have fill := (fan.project_straight m tx pin no).fills fan.toStage sh m.1 du a
  exact fill.share fan.toStage sh m.1 (app.copies.back sh mf)
    (fan.virtual_image vp m (app.hit num read sv pb)) av ((fan.prep.1.order fan.ih kd fan.ka).1.mp tx)

end InfinitaryCombinatorics.Jensen.Morass
