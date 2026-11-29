axiom Person : Type
axiom name: Person → String
axiom is_schooled: Person → Prop
axiom is_educated: Person → Prop
axiom is_chhaka: Person → Prop
axiom is_chakvardhan : Person -> Prop

-- Riskiest axiom of all!!! Requires citation and a PhD to decipher
axiom hvk : Person
axiom hvk_name : name hvk = "hvk"

-- Who is an HVK?
def is_hvk (P : Person) : Prop := name P = "hvk"

-- Divam's Little Axiom: HVK is Chakvardhan
axiom divams_little_axiom : ∀ P : Person, is_hvk P → (is_chakvardhan P)
-- Divam's Big Axiom: If you are a Chakvardhan, you can't be schooled
axiom divams_big_axiom : ∀ P : Person, is_chakvardhan P → ¬ is_schooled P
-- Common Sense: Schooled iff Educated
axiom schooled_iff_educated : ∀ P : Person, is_schooled P ↔ is_educated P
-- Every person who is not educated is a chhaka
axiom all_not_educated_are_chakkas : ∀ P : Person, ¬ is_educated P → is_chhaka P

theorem hvk_is_chhaka : is_chhaka hvk := by
  -- hvk is an hvk
  have h_hvk : is_hvk hvk := hvk_name
  -- hvk is a chakvardhan
  have h_chakv : is_chakvardhan hvk := (divams_little_axiom hvk) h_hvk
  -- hvk is not schooled
  have h_not_schooled : ¬ is_schooled hvk := (divams_big_axiom hvk) h_chakv
  -- hvk is not educated
  have h_not_educated : ¬ is_educated hvk := by 
    intro h_educated
    exact h_not_schooled ((schooled_iff_educated hvk).mpr h_educated)
  -- hvk is a chhaka
  exact all_not_educated_are_chakkas hvk h_not_educated

