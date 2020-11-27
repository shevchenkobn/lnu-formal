/**
 * Types & type members starting with lowercase letter are considered private.
 */

method Main() {
  var tree := Node(
    Node(
      Null,
      1,
      Null
    ),
    0,
    Node(
      Node(
        Null,
        2,
        Null
      ),
      1,
      Null
    )
  );
  print "size: ", Size(tree), "; minDepth: ", MinDepth(tree);
  assert MinDepth(tree) <= Size(tree);
}

function method MinDepth(tree: Tree) : nat
  ensures MinDepth(tree) <= Size(tree)
  decreases tree
{
  if tree == Null
    then 0
    else
      var leftDepth := MinDepth(tree.left) + 1;
      var rightDepth := MinDepth(tree.right) + 1;
      if leftDepth >= rightDepth then rightDepth else leftDepth
}
  

function method Size(tree: Tree) : nat 
  decreases tree
  ensures tree == Null ==> Size(tree) == 0
  ensures tree != Null ==> Size(tree) == 1 + Size(tree.left) + Size(tree.right)
{
  if tree == Null
    then 0
  else
    1 + Size(tree.left) + Size(tree.right)
}

datatype Tree = Null | Node(left: Tree, data: int, right: Tree)
